/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
import Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

/-!
# A block step of SU(2) carries a change of the fine field to a change of the coarse field

Namespace `Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D`.

## What it binds

`linDer`, `rightDer` (root 2684): derivatives along linear fields and right moves; `paramFree`,
`paramMean`, `linDer_paramMean`, `linDer_paramFree`, `lawInvariant_haar` (root 2694): the free
energy and the mean of a potential with a parameter, and their derivatives along a move that keeps
the law; `jointPotential`, `linkExponent`, `linkFree`, `stepFree`, `matrixHom`,
`stepStapledWeight_eq_exp_neg_stepFree` (root 2741): the block step on matrix fields;
`towerLevelWeight` (root 845): the weight of a level of the ladder; `towerBlock` (root 2589): the
mean of a function of the finest field with the field of a level held; `wilsonFieldPotential`
(root 2702).

## What it proves

1. ONE LINK (`linkFlux_equation`). `linkLog φ ρ (b, v)` is the logarithm of the density
   `exp (φ (b* v)) / Z(b)` of a coarse link `v` whose block average, times the sharpness, is `b`.
   `linkFlux` is an explicit field in `v`, smooth in `b` (`b = 0` included), linear in the velocity
   `D` of `b`, and
   `∑ᵢ (∂ᵢ jᵢ + jᵢ φ (b* v eᵢ)) = -∂_D log density`:
   the change of the density with its block average is the divergence of the field.
2. ONE BLOCK STEP (`carriesChange_step`). `CarriesChange e ρ F Y R` says: at every field of the
   group the derivative of the potential `F` in a parameter is the divergence of the field `Y`
   against `F` plus the remainder `R`. If the fine potential carries a change, the potential after
   the step carries one: the new field at a coarse link is the mean, with the coarse field held, of
   the field of the link at the velocity of its block average (`carriedFlux`), the new remainder is
   the mean of the remainder (`carriedRest`). The block averages may move with the parameter; that
   motion enters the velocity alone.
3. EVERY LEVEL (`ladder_carriesChange`), and ANY TWO LADDERS WITH ONE FIRST POTENTIAL
   (`two_ladders`): at every level and every field of the group their potentials differ by the
   integral over `[0, 1]` of the divergence of one explicit field.
4. SU(2) (`quatFrame_su2`, `quatHom_su2`): the real multiples of its matrices are a quaternion
   frame for the real part of the trace, and the carrier of the ladder of SU(2) takes values in it.
5. THE STAPLED STEP (`stepFree_eq_stepPot`, `frameMap_stapledMean`): the free energy of root 2741 is
   the potential after the step with the average `stapledMean` over the 192 stapled paths.
6. THE LADDER AND ITS COUPLING (`exists_level_derivative`, `su2_exists_level_change`): for
   sharpnesses that are smooth functions of the coupling `β`, the logarithm of the weight of every
   level `k` has the derivative
   `towerBlock (Wilson's action) k V - (the divergence of a smooth field)`:
   the mean of the action with the field of the level held, less a divergence. The change of the
   sharpnesses enters the field alone.

## The proof

One link: `φ (b* v)` is a coordinate on the three-sphere, so with `mₙ(s) = ∫₀¹ tⁿ exp (t s) dt` the
field is `m₂(s) φ (D* v eᵢ)` less a radial field that makes up for the change of `log Z`; the radial
part solves one ordinary equation (`linkRadial_equation`), read from two integrations by parts on
the group. One step: the derivative of the joint potential in the parameter is a sum of divergences
in the coarse and in the fine links plus the remainder, point by point (`pointwise_equation`); under
the mean with the coarse field held a divergence in a fine link has mean zero by the invariance of
the Haar measure, and a divergence in a coarse link is the divergence of the mean.

## The row

Root 2694 holds the derivatives of a free energy along lifts, root 2741 the block step as a smooth
free energy, root 2589 the mean of a function of the finest field at a level. This module adds the
comparison of two free energies: of two ladders, or of one ladder at two couplings.

## The constants at the values the hypotheses force

The statements are identities: they carry no constant.

## The controls

With averages that do not move, `Y = 0` and `R = 0`, every term is zero. At the average `b = 0` the
field is `φ (D* v eᵢ) / 3` and its divergence is `-φ (D* v)`, the change of the logarithm of the
density there. With `F = t S` and averages that do not move the field after a step is zero and the
remainder is the mean of `S`. The forged claim leaves the remainder out.

## The field it works towards

The second invariant of the quadratic form of a level at the unit field (`margAniso`, root 2782), of
the member `form` of `LevelBounds` (root 2727): the ladder with the stapled average and the one
with the reflected average have one first potential. Through `su2_chartModulusOfLevelWeights`
(root 2727) for the chart modulus of the weight of every level (the ingredient (iii-a) of root
845), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorem of SU(2) (root 2769).

## The names it supplies

`expMom`; `contDiff_expMomKernel`; `contDiff_expMom`; `hasDerivAt_unit_integral`;
`hasDerivAt_expMom`; `expMom_equation`; `hasDerivAt_pow_mul_expMom`; `QuatFrame`; `lpair`;
`quat_parseval_at`; `contDiff_lpair`; `lpair_smul_left`; `lpair_add_left`; `lpair_neg_right`;
`lpair_smul_right`; `pairCLM`; `pairCLM_apply`; `hasFDerivAt_lpair`; `rightDer_pair_term`;
`sum_rightDer_pair_term`; `QuatHom`; `linkMass`; `linkMoment`; `linkRadial`; `linkRadialDer`;
`contDiff_linkMass`; `contDiff_linkMoment`; `linkMass_pos`; `lawInvariant_quat`;
`integral_pair_mul_exp`; `hasDerivAt_integral_link`; `hasDerivAt_linkMass_ray`;
`hasDerivAt_linkMoment_ray`; `contDiff_radialKernel`; `contDiff_linkRadial`;
`hasDerivAt_linkRadial`; `linkRadial_equation`; `hasDerivAt_line`; `hasDerivAt_along`;
`fderiv_eq_of_line`; `deriv_mem_of_closed`; `linkLog`; `linkFlux`; `lpair_zero_right`;
`lpair_zero_left`; `fderiv_lpair`; `contDiff_linkLog`; `fderiv_linkLog`; `fderiv_linkLog_right`;
`contDiff_linkFlux`; `fderiv_linkLog_left`; `rightDer_weighted`; `sum_rightDer_combination`;
`flux_algebra`; `linkFlux_equation`; `paramMean_congr`; `paramMean_sub`; `paramMean_sum`;
`linDer_paramMean_sub`; `paramMean_div_eq_zero`; `fderiv_paramFree`; `dirAt`; `fieldDiv`;
`CarriesChange`; `FrameAverage`; `avgVelocity`; `fineCLM`; `velocity_direction`; `avgStepPot`;
`avgStepFree`; `carriedFlux`; `carriedRest`; `contDiff_coarse`; `contDiff_average`;
`contDiff_avgStepPot`; `contDiff_avgVelocity`; `contDiff_carriedIntegrand`;
`contDiff_avgStepFree`; `fderiv_avgStepPot`; `lawInvariant_link`; `logChange`; `coarseDiv`;
`fineDiv`; `pointwise_equation`; `carriesChange_step`; `contDiff_fieldDiv`;
`CarriesChange.sub_eq_integral`; `fieldDiv_zero`; `carriesChange_const`; `FrameMap`; `stepPot`;
`avgStepFree_eq_stepPot`; `levelPot`; `ladderPot`; `ladderFlux`; `ladderRest`;
`ladderPot_eq_levelPot`; `ladderRest_zero`; `ladder_carriesChange`; `levelPot_sub_eq_integral`;
`betweenAverages`; `frameAverage_between`; `two_ladders`; `Mat2`; `su2Dir`; `quatSpace`;
`mem_quatSpace_iff`; `quat_form`; `quat_mul_mem`; `quat_star_mem`; `su2Dir_sq`; `su2Dir_mem`;
`su2Dir_skew`; `su2_parseval`; `quatFrame_su2`; `quat_one_mem`; `det_eq_one_of_quat`;
`exp_mem_quat`; `su2Move`; `su2_mem_quat`; `su2Lie`; `su2Hom`; `su2Hom_eq`; `exists_su2Hom_eq`;
`unitaryHom_su2`; `mul_star_of_unitaryHom`; `su2Hom_quat`; `su2Hom_move`; `quatHom_su2`;
`stapledMean`; `fieldWordVal_pathWord_comp`; `linkExponent_eq_lpair`; `jointPotential_eq`;
`stepFree_eq_stepPot`; `frameMap_stapledMean`; `frameAverage_stapledMean`; `exp_neg_avgStepPot`;
`wilsonFieldPotential_linear`; `exists_level_change`; `exists_level_derivative`; `su2_plaq_eq`;
`su2_exists_level_change`.

## The domain of the statements

Sections 1 to 10: every finite-dimensional normed algebra with an involution and a quaternion frame,
every compact group with a homomorphism into the units of the frame that holds the one-parameter
subgroups of the three directions, every smooth family of block averages with values in the frame.
Section 13: the ladders over the boxes `scaleBox4D k Nc`, every box `Nc`, every depth, every
coupling. Sections 11 and 14: SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (towerLevelWeight towerLevelWeight_top towerLevelWeight_step weightCondFluctExpect)
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
  (levelStep towerBlock towerBlock_top towerBlock_step)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer contDiff_linDer hasFDerivAt_of_smooth linDer_sub_fun linDer_const_mul_fun
    linDer_zero_fun rightField leftField rightDer rightDer_apply contDiff_rightDer
    hasDerivAt_mul_exp)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas potMean potFree potInt_pos)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (LawInvariant lawInvariant_zero lawInvariant_congr lawInvariant_of_flow
    integrable_comp_compact contDiff_integral_param hasFDerivAt_integral_param linDer_mul_fun
    linDer_exp_neg_fun paramFree paramMean paramCov paramMean_add bddMeas_param
    contDiff_paramFree contDiff_paramMean linDer_paramMean linDer_paramFree unitOn
    continuous_unitOn lawInvariant_haar rightField_prod)
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
  (firstPartial firstPartial_smooth firstPartial_spec unit_interval_smooth
    compact_integral_deriv)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (FieldLetter fieldLetterVal fieldWordVal wordFun wordsFun contDiff_fieldWordVal
    wilsonFieldPotential contDiff_wilsonFieldPotential wilsonFieldPotential_group)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D

noncomputable section

/-! ## Section 1. The moments of an exponential over the unit interval -/

section Moments

/-- The moment `∫₀¹ tⁿ exp (t s) dt`. -/
def expMom (n : ℕ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ n * Real.exp (t * s)

theorem contDiff_expMomKernel (n : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ p.2 ^ n * Real.exp (p.2 * p.1) :=
  (contDiff_snd.pow n).mul (contDiff_snd.mul contDiff_fst).exp

theorem contDiff_expMom (n : ℕ) : ContDiff ℝ ∞ (expMom n) :=
  unit_interval_smooth (contDiff_expMomKernel n)

/-- The derivative under an integral over the unit interval. -/
theorem hasDerivAt_unit_integral {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {f' : ℝ → ℝ} {s : ℝ}
    (hd : ∀ t, HasDerivAt (fun r ↦ f (r, t)) (f' t) s) :
    HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..1, f (r, t)) (∫ t in (0 : ℝ)..1, f' t) s := by
  have h := compact_integral_deriv (μ := (volume : Measure ℝ)) isCompact_Icc
    (K := Set.Icc (0 : ℝ) 1) hf s
  have e : ∀ g : ℝ → ℝ, ∫ t in (0 : ℝ)..1, g t = ∫ t in Set.Icc (0 : ℝ) 1, g t := fun g ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [e]
  refine h.hasDerivAt.congr_deriv ?_
  have hc : Continuous fun y : ℝ ↦ firstPartial f (s, y) :=
    (firstPartial_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  rw [ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact isCompact_Icc)]
  exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦
    (firstPartial_spec hf s y).hasDerivAt.unique (hd y)

theorem hasDerivAt_expMom (n : ℕ) (s : ℝ) : HasDerivAt (expMom n) (expMom (n + 1) s) s :=
  hasDerivAt_unit_integral (contDiff_expMomKernel n)
    (f' := fun t ↦ t ^ (n + 1) * Real.exp (t * s)) fun t ↦ by
      refine (((hasDerivAt_id s).const_mul t).exp.const_mul (t ^ n)).congr_deriv ?_
      simp only [id_eq, mul_one]
      ring

/-- **The equation of the moments**: `s ∫ tⁿ⁺¹ exp (t s) + (n + 1) ∫ tⁿ exp (t s) = exp s`. -/
theorem expMom_equation (n : ℕ) (s : ℝ) :
    s * expMom (n + 1) s + (n + 1) * expMom n s = Real.exp s := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * Real.exp (t * s))
      (s * (t ^ (n + 1) * Real.exp (t * s)) + (n + 1) * (t ^ n * Real.exp (t * s))) t :=
    fun t _ ↦ by
      refine ((hasDerivAt_pow (n + 1) t).mul ((hasDerivAt_id t).mul_const s).exp).congr_deriv ?_
      simp only [id_eq, one_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring
  have hc : ∀ m : ℕ, Continuous fun t : ℝ ↦ t ^ m * Real.exp (t * s) := fun m ↦
    (continuous_pow m).mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have i1 : IntervalIntegrable (fun t : ℝ ↦ s * (t ^ (n + 1) * Real.exp (t * s))) volume 0 1 :=
    (continuous_const.mul (hc (n + 1))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ ↦ ((n : ℝ) + 1) * (t ^ n * Real.exp (t * s)))
      volume 0 1 := (continuous_const.mul (hc n)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  rw [one_pow, one_mul, one_mul, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at h
  exact h

/-- The derivative of `uⁿ⁺¹ ∫ tⁿ exp (t u s) dt` in `u` is `uⁿ exp (u s)`. -/
theorem hasDerivAt_pow_mul_expMom (n : ℕ) (s u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ (n + 1) * expMom n (u * s)) (u ^ n * Real.exp (u * s)) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ expMom n (u * s)) (expMom (n + 1) (u * s) * s) u :=
    HasDerivAt.comp (h₂ := expMom n) (h := fun u : ℝ ↦ u * s) u (hasDerivAt_expMom n (u * s))
      (by simpa only [one_mul] using (hasDerivAt_id' u).mul_const s)
  refine ((hasDerivAt_pow (n + 1) u).mul h1).congr_deriv ?_
  rw [← expMom_equation n (u * s), Nat.add_sub_cancel]
  push_cast
  ring

end Moments

/-! ## Section 2. Quaternion frames of an algebra and the pairing of two elements -/

section Frame

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M]

/-- **A quaternion frame of an algebra**: a space `Q` closed under products and stars, three
    directions of it with the square minus one, and a linear form `φ` for which the product of two
    elements of `Q` is read from their coordinates along the unit and along the three directions.
    The real multiples of the matrices of SU(2) with `φ = Re tr` are one (`quatFrame_su2`). -/
structure QuatFrame (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (Q : Submodule ℝ M) : Prop where
  sq : ∀ i, e i * e i = -1
  dir : ∀ i, e i ∈ Q
  mul : ∀ {x y : M}, x ∈ Q → y ∈ Q → x * y ∈ Q
  star : ∀ {x : M}, x ∈ Q → star x ∈ Q
  parseval : ∀ {b D : M}, b ∈ Q → D ∈ Q →
    φ (Star.star b) * φ (Star.star D) + ∑ i, φ (Star.star b * e i) * φ (Star.star D * e i) =
      2 * φ (Star.star b * D)

/-- The pairing `φ (b* v)` of two elements. -/
def lpair (φ : M →L[ℝ] ℝ) (b v : M) : ℝ := φ (star b * v)

variable {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
/-- **At a unit `v` of the frame**: the values of two linear forms at `v` and along its three
    directions. -/
theorem quat_parseval_at (hq : QuatFrame φ e Q) {b D v : M} (hb : b ∈ Q) (hD : D ∈ Q)
    (hv : v ∈ Q) (h1 : v * star v = 1) :
    lpair φ b v * lpair φ D v + ∑ i, lpair φ b (v * e i) * lpair φ D (v * e i) =
      2 * lpair φ b D := by
  have h := hq.parseval (hq.mul (hq.star hv) hb) (hq.mul (hq.star hv) hD)
  simp only [star_mul, star_star] at h
  have h2 : star b * v * (star v * D) = star b * D := by
    rw [mul_assoc, ← mul_assoc v, h1, one_mul]
  rw [h2] at h
  unfold lpair
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, mul_assoc]

omit [FiniteDimensional ℝ M] in
theorem contDiff_lpair : ContDiff ℝ ∞ fun p : M × M ↦ lpair φ p.1 p.2 :=
  φ.contDiff.comp (((starL' ℝ : M ≃L[ℝ] M).contDiff.comp contDiff_fst).mul contDiff_snd)

omit [NormedStarGroup M] [FiniteDimensional ℝ M] in
theorem lpair_smul_left (c : ℝ) (b v : M) : lpair φ (c • b) v = c * lpair φ b v := by
  unfold lpair
  rw [star_smul, star_trivial c, smul_mul_assoc, map_smul, smul_eq_mul]

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem lpair_add_left (b b' v : M) : lpair φ (b + b') v = lpair φ b v + lpair φ b' v := by
  unfold lpair
  rw [star_add, add_mul, map_add]

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem lpair_neg_right (b v : M) : lpair φ b (-v) = -lpair φ b v := by
  unfold lpair
  rw [mul_neg, map_neg]

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem lpair_smul_right (c : ℝ) (b v : M) : lpair φ b (c • v) = c * lpair φ b v := by
  unfold lpair
  rw [mul_smul_comm, map_smul, smul_eq_mul]

/-- The pairing with a fixed matrix as a continuous linear form. -/
def pairCLM (φ : M →L[ℝ] ℝ) (b : M) : M →L[ℝ] ℝ :=
  φ.comp (ContinuousLinearMap.mul ℝ M (star b))

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem pairCLM_apply (b v : M) : pairCLM φ b v = lpair φ b v := rfl

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem hasFDerivAt_lpair (b v : M) : HasFDerivAt (lpair φ b) (pairCLM φ b) v :=
  (pairCLM φ b).hasFDerivAt

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
/-- The derivative along a right move of a function of one pairing times the other pairing along
    the move. -/
theorem rightDer_pair_term {f : ℝ → ℝ} {f' : ℝ} {b v : M} (hc : ContDiff ℝ ∞ f)
    (hf : HasDerivAt f f' (lpair φ b v)) (D x : M) :
    rightDer x (fun w ↦ f (lpair φ b w) * lpair φ D (w * x)) v =
      f' * lpair φ b (v * x) * lpair φ D (v * x) + f (lpair φ b v) * lpair φ D (v * x * x) := by
  have c1 : ContDiff ℝ ∞ fun w ↦ f (lpair φ b w) := hc.comp (pairCLM φ b).contDiff
  have c2 : ContDiff ℝ ∞ fun w ↦ lpair φ D (w * x) := ((pairCLM φ D).comp (rightField x)).contDiff
  have e1 : linDer (rightField x) (fun w ↦ f (lpair φ b w)) v = f' * lpair φ b (v * x) := by
    have h1 : HasFDerivAt (fun w ↦ f (lpair φ b w)) (f' • pairCLM φ b) v :=
      hf.comp_hasFDerivAt v (hasFDerivAt_lpair b v)
    exact DFunLike.congr_fun h1.fderiv (v * x)
  have e2 : linDer (rightField x) (fun w ↦ lpair φ D (w * x)) v = lpair φ D (v * x * x) := by
    have h2 : HasFDerivAt (fun w ↦ lpair φ D (w * x)) ((pairCLM φ D).comp (rightField x)) v :=
      ((pairCLM φ D).comp (rightField x)).hasFDerivAt
    exact DFunLike.congr_fun h2.fderiv (v * x)
  have h := linDer_mul_fun c1 c2 (rightField x) v
  rw [e1, e2] at h
  exact h

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
/-- **The divergence of the field `f (φ (b* v))` times the projection of `D`.** -/
theorem sum_rightDer_pair_term (hq : QuatFrame φ e Q) {f : ℝ → ℝ} {f' : ℝ} {b D v : M} (hb : b ∈ Q)
    (hD : D ∈ Q) (hv : v ∈ Q) (h1 : v * star v = 1) (hc : ContDiff ℝ ∞ f)
    (hf : HasDerivAt f f' (lpair φ b v)) :
    ∑ i, rightDer (e i) (fun w ↦ f (lpair φ b w) * lpair φ D (w * e i)) v =
      f' * (2 * lpair φ b D - lpair φ b v * lpair φ D v) - 3 * f (lpair φ b v) * lpair φ D v := by
  have h2 : ∀ i, v * e i * e i = -v := fun i ↦ by
    rw [mul_assoc, hq.sq, mul_neg, mul_one]
  have h3 : ∑ i, lpair φ b (v * e i) * lpair φ D (v * e i) =
      2 * lpair φ b D - lpair φ b v * lpair φ D v := by
    linarith [quat_parseval_at hq hb hD hv h1]
  simp only [rightDer_pair_term hc hf, h2, lpair_neg_right, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h3, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Frame

/-- **A continuous homomorphism of a group into the units of a quaternion frame** whose values
    hold the one-parameter subgroups of the three directions. -/
structure QuatHom {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] (e : Fin 3 → M)
    (Q : Submodule ℝ M) {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →* M) : Prop where
  cont : Continuous ρ
  unit : ∀ g, ρ g * star (ρ g) = 1
  quat : ∀ g, ρ g ∈ Q
  move : ∀ i, ∃ gam : ℝ → G, ∀ t, ρ (gam t) = NormedSpace.exp (t • e i)

section Link

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The normaliser `∫ exp (φ (b* g)) dg` of the kernel of a link with the parameter `b`. -/
def linkMass (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : M) : ℝ :=
  ∫ g, Real.exp (lpair φ b (ρ g)) ∂(probHaar G)

/-- The mean of the third moment of the exponential. -/
def linkMoment (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : M) : ℝ :=
  ∫ g, expMom 3 (lpair φ b (ρ g)) ∂(probHaar G)

/-- The radial function of the field of a link. -/
def linkRadial (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : M) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ 4 * linkMoment φ ρ (u • b) * expMom 2 (u * s)

/-- The derivative of the radial function. -/
def linkRadialDer (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : M) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ 5 * linkMoment φ ρ (u • b) * expMom 3 (u * s)

variable {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

omit [SecondCountableTopology G] in
theorem contDiff_linkMass {ρ : G →* M} (hρ : Continuous ρ) :
    ContDiff ℝ ∞ (linkMass φ ρ) :=
  contDiff_integral_param (probHaar G) hρ (G := fun p : M × M ↦ Real.exp (lpair φ p.1 p.2))
    contDiff_lpair.exp

omit [SecondCountableTopology G] in
theorem contDiff_linkMoment {ρ : G →* M} (hρ : Continuous ρ) :
    ContDiff ℝ ∞ (linkMoment φ ρ) :=
  contDiff_integral_param (probHaar G) hρ
    (G := fun p : M × M ↦ expMom 3 (lpair φ p.1 p.2)) ((contDiff_expMom 3).comp contDiff_lpair)

omit [FiniteDimensional ℝ M] [SecondCountableTopology G] in
theorem linkMass_pos {ρ : G →* M} (hρ : Continuous ρ) (b : M) : 0 < linkMass φ ρ b := by
  have hc : Continuous fun g ↦ Real.exp (lpair φ b (ρ g)) :=
    Real.continuous_exp.comp ((pairCLM φ b).continuous.comp hρ)
  have h := potInt_pos (probHaar G) (Φ := fun g ↦ -lpair φ b (ρ g))
    (bddMeas_param hρ (Q := fun p : M × M ↦ -lpair φ p.1 p.2) contDiff_lpair.continuous.neg b)
  simp only [neg_neg] at h
  exact h

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- The mean of the derivative along the right move of a direction is zero. -/
theorem lawInvariant_quat [CompleteSpace M] {ρ : G →* M} (hρ : QuatHom e Q ρ) (i : Fin 3) :
    LawInvariant (probHaar G) ρ (rightField (e i)) := by
  obtain ⟨gam, hg⟩ := hρ.move i
  refine lawInvariant_of_flow (T := fun t g ↦ 1 * g * gam t) hρ.cont
    (fun t ↦ measurePreserving_bilateral_mul G 1 (gam t)) (fun g ↦ ?_) (fun g t ↦ ?_)
  · rw [one_mul, map_mul, hg, zero_smul, NormedSpace.exp_zero, mul_one]
  · simp only [one_mul, map_mul, hg]
    exact hasDerivAt_mul_exp (ρ g) (e i) t

omit [NormedStarGroup M] [StarModule ℝ M] in
/-- **The mean of a linear form under the kernel of a link.** -/
theorem integral_pair_mul_exp (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b D : M} (hb : b ∈ Q) (hD : D ∈ Q) :
    ∫ g, lpair φ D (ρ g) * Real.exp (lpair φ b (ρ g)) ∂(probHaar G) =
      2 * lpair φ b D * linkMoment φ ρ b := by
  have hs : ∀ i, ContDiff ℝ ∞ fun w : M ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i) :=
    fun i ↦ ((contDiff_expMom 2).comp (pairCLM φ b).contDiff).mul
      ((pairCLM φ D).comp (rightField (e i))).contDiff
  have h0 : ∀ i, ∫ g, rightDer (e i)
      (fun w ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i)) (ρ g) ∂(probHaar G) = 0 :=
    fun i ↦ lawInvariant_quat hρ i _ (hs i)
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun g ↦ rightDer (e i)
      (fun w ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i)) (ρ g)) (probHaar G) := fun i _ ↦
    integrable_comp_compact (probHaar G) ((contDiff_rightDer (hs i) _).continuous.comp hρ.cont)
  have h1 := integral_finsetSum Finset.univ hi
  simp only [h0, Finset.sum_const_zero] at h1
  have h2 : ∀ g, ∑ i, rightDer (e i)
      (fun w ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i)) (ρ g) =
        2 * lpair φ b D * expMom 3 (lpair φ b (ρ g)) -
          lpair φ D (ρ g) * Real.exp (lpair φ b (ρ g)) := fun g ↦ by
    rw [sum_rightDer_pair_term hq hb hD (hρ.quat g) (hρ.unit g) (contDiff_expMom 2)
        (hasDerivAt_expMom 2 _),
      ← expMom_equation 2 (lpair φ b (ρ g))]
    push_cast
    ring
  simp only [h2] at h1
  have c1 : Continuous fun g ↦ 2 * lpair φ b D * expMom 3 (lpair φ b (ρ g)) :=
    continuous_const.mul
      ((contDiff_expMom 3).continuous.comp ((pairCLM φ b).continuous.comp hρ.cont))
  have c2 : Continuous fun g ↦ lpair φ D (ρ g) * Real.exp (lpair φ b (ρ g)) :=
    ((pairCLM φ D).continuous.comp hρ.cont).mul
      (Real.continuous_exp.comp ((pairCLM φ b).continuous.comp hρ.cont))
  rw [integral_sub (integrable_comp_compact _ c1) (integrable_comp_compact _ c2),
    integral_const_mul] at h1
  exact (sub_eq_zero.mp h1).symm

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] in
/-- The derivative in a real parameter of a mean over the group. -/
theorem hasDerivAt_integral_link {ρ : G →* M} (hρ : Continuous ρ) {f : ℝ × M → ℝ}
    (hf : ContDiff ℝ ∞ f) {f' : G → ℝ} {u : ℝ}
    (hd : ∀ g, HasDerivAt (fun r ↦ f (r, ρ g)) (f' g) u) :
    HasDerivAt (fun r ↦ ∫ g, f (r, ρ g) ∂(probHaar G)) (∫ g, f' g ∂(probHaar G)) u := by
  refine (hasFDerivAt_integral_param (probHaar G) hρ hf u).hasDerivAt.congr_deriv ?_
  have hc : Continuous fun g ↦ firstPartial f (u, ρ g) :=
    (firstPartial_smooth hf).continuous.comp (continuous_const.prodMk hρ)
  rw [ContinuousLinearMap.integral_apply (integrable_comp_compact _ hc)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    (firstPartial_spec hf u (ρ g)).hasDerivAt.unique (hd g))

omit [NormedStarGroup M] in
/-- The normaliser along a ray. -/
theorem hasDerivAt_linkMass_ray (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b : M} (hb : b ∈ Q) (u : ℝ) : HasDerivAt (fun r : ℝ ↦ linkMass φ ρ (r • b))
      (2 * u * lpair φ b b * linkMoment φ ρ (u • b)) u := by
  have h1 := hasDerivAt_integral_link hρ.cont (f := fun p : ℝ × M ↦ Real.exp (p.1 * lpair φ b p.2))
    ((contDiff_fst.mul ((pairCLM φ b).contDiff.comp contDiff_snd)).exp)
    (f' := fun g ↦ lpair φ b (ρ g) * Real.exp (u * lpair φ b (ρ g))) (u := u) fun g ↦ by
      refine (((hasDerivAt_id u).mul_const (lpair φ b (ρ g))).exp).congr_deriv ?_
      simp only [id_eq, one_mul]
      ring
  have h2 := integral_pair_mul_exp hq hρ (Q.smul_mem u hb) hb
  simp only [lpair_smul_left] at h2
  rw [h2] at h1
  have e : (fun r : ℝ ↦ linkMass φ ρ (r • b)) =
      fun r ↦ ∫ g, Real.exp (r * lpair φ b (ρ g)) ∂(probHaar G) := funext fun r ↦ by
    unfold linkMass
    simp only [lpair_smul_left]
  rw [e]
  refine h1.congr_deriv ?_
  ring

omit [NormedStarGroup M] in
/-- The third moment along a ray. -/
theorem hasDerivAt_linkMoment_ray {ρ : G →* M} (hρ : Continuous ρ) (b : M) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r ^ 4 * linkMoment φ ρ (r • b)) (u ^ 3 * linkMass φ ρ (u • b)) u := by
  have h1 := hasDerivAt_integral_link hρ
    (f := fun p : ℝ × M ↦ p.1 ^ 4 * expMom 3 (p.1 * lpair φ b p.2))
    ((contDiff_fst.pow 4).mul ((contDiff_expMom 3).comp
      (contDiff_fst.mul ((pairCLM φ b).contDiff.comp contDiff_snd))))
    (f' := fun g ↦ u ^ 3 * Real.exp (u * lpair φ b (ρ g))) (u := u)
    fun g ↦ hasDerivAt_pow_mul_expMom 3 (lpair φ b (ρ g)) u
  have e : (fun r : ℝ ↦ r ^ 4 * linkMoment φ ρ (r • b)) =
      fun r ↦ ∫ g, r ^ 4 * expMom 3 (r * lpair φ b (ρ g)) ∂(probHaar G) := funext fun r ↦ by
    unfold linkMoment
    rw [← integral_const_mul]
    simp only [lpair_smul_left]
  have e' : u ^ 3 * linkMass φ ρ (u • b) =
      ∫ g, u ^ 3 * Real.exp (u * lpair φ b (ρ g)) ∂(probHaar G) := by
    unfold linkMass
    rw [← integral_const_mul]
    simp only [lpair_smul_left]
  rw [e, e']
  exact h1

omit [SecondCountableTopology G] in
theorem contDiff_radialKernel {ρ : G →* M} (hρ : Continuous ρ) (n k : ℕ) :
    ContDiff ℝ ∞ fun p : (M × ℝ) × ℝ ↦
      p.2 ^ n * linkMoment φ ρ (p.2 • p.1.1) * expMom k (p.2 * p.1.2) :=
  ((contDiff_snd.pow n).mul ((contDiff_linkMoment hρ).comp
    (contDiff_snd.smul (contDiff_fst.comp contDiff_fst)))).mul ((contDiff_expMom k).comp
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))

omit [SecondCountableTopology G] in
theorem contDiff_linkRadial {ρ : G →* M} (hρ : Continuous ρ) :
    ContDiff ℝ ∞ fun p : M × ℝ ↦ linkRadial φ ρ p.1 p.2 :=
  unit_interval_smooth (contDiff_radialKernel hρ 4 2)

omit [SecondCountableTopology G] in
theorem hasDerivAt_linkRadial {ρ : G →* M} (hρ : Continuous ρ) (b : M) (s : ℝ) :
    HasDerivAt (linkRadial φ ρ b) (linkRadialDer φ ρ b s) s :=
  hasDerivAt_unit_integral
    (f := fun p : ℝ × ℝ ↦ p.2 ^ 4 * linkMoment φ ρ (p.2 • b) * expMom 2 (p.2 * p.1))
    ((contDiff_radialKernel hρ 4 2).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
    (f' := fun u ↦ u ^ 5 * linkMoment φ ρ (u • b) * expMom 3 (u * s)) fun u ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ expMom 2 (u * r)) (expMom 3 (u * s) * u) s :=
        HasDerivAt.comp (h₂ := expMom 2) (h := fun r : ℝ ↦ u * r) s (hasDerivAt_expMom 2 (u * s))
          (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul u)
      refine (h1.const_mul (u ^ 4 * linkMoment φ ρ (u • b))).congr_deriv ?_
      ring

/-- **The equation of the radial function.** -/
theorem linkRadial_equation (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b : M} (hb : b ∈ Q) (s : ℝ) :
    (2 * lpair φ b b - s ^ 2) * linkRadialDer φ ρ b s - 3 * s * linkRadial φ ρ b s =
      linkMass φ ρ b * expMom 3 s - linkMoment φ ρ b * Real.exp s := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ ↦ linkMass φ ρ (u • b) * (u ^ 4 * expMom 3 (u * s)) -
        u ^ 4 * linkMoment φ ρ (u • b) * Real.exp (u * s))
      ((2 * lpair φ b b - s ^ 2) * (u ^ 5 * linkMoment φ ρ (u • b) * expMom 3 (u * s)) -
        3 * s * (u ^ 4 * linkMoment φ ρ (u • b) * expMom 2 (u * s))) u := fun u _ ↦ by
    have h1 := (hasDerivAt_linkMass_ray hq hρ hb u).mul (hasDerivAt_pow_mul_expMom 3 s u)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * s)) (Real.exp (u * s) * s) u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const s).exp
    have h3 := (hasDerivAt_linkMoment_ray (φ := φ) hρ.cont b u).mul h2
    refine (h1.sub h3).congr_deriv ?_
    have h4 := expMom_equation 2 (u * s)
    push_cast at h4
    simp only [← h4]
    ring
  have c1 : Continuous fun u : ℝ ↦ u ^ 5 * linkMoment φ ρ (u • b) * expMom 3 (u * s) :=
    (contDiff_radialKernel hρ.cont 5 3).continuous.comp
      (Continuous.prodMk (continuous_const (y := (b, s))) continuous_id)
  have c2 : Continuous fun u : ℝ ↦ u ^ 4 * linkMoment φ ρ (u • b) * expMom 2 (u * s) :=
    (contDiff_radialKernel hρ.cont 4 2).continuous.comp
      (Continuous.prodMk (continuous_const (y := (b, s))) continuous_id)
  have i1 : IntervalIntegrable (fun u : ℝ ↦ (2 * lpair φ b b - s ^ 2) *
      (u ^ 5 * linkMoment φ ρ (u • b) * expMom 3 (u * s))) volume 0 1 :=
    (continuous_const.mul c1).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun u : ℝ ↦ 3 * s *
      (u ^ 4 * linkMoment φ ρ (u • b) * expMom 2 (u * s))) volume 0 1 :=
    (continuous_const.mul c2).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [one_smul, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, sub_zero] at h
  exact h

end Link

/-! ## Section 4. Derivatives along lines -/

section Lines

variable {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The line through `x` in the direction `w`. -/
theorem hasDerivAt_line (x w : A) : HasDerivAt (fun r : ℝ ↦ x + r • w) w 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x

/-- The derivative of a smooth function along a line. -/
theorem hasDerivAt_along {f : A → V} (hf : ContDiff ℝ ∞ f) (x w : A) :
    HasDerivAt (fun r : ℝ ↦ f (x + r • w)) (fderiv ℝ f x w) 0 := by
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((hf.differentiable (by simp)) x).hasFDerivAt
  exact h2.comp_hasDerivAt 0 (hasDerivAt_line x w)

/-- Two smooth functions that agree along two lines have the same derivatives along them. -/
theorem fderiv_eq_of_line {f : A → V} {g : B → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x w : A} {y u : B} (h : ∀ r : ℝ, f (x + r • w) = g (y + r • u)) :
    fderiv ℝ f x w = fderiv ℝ g y u := by
  have h1 := hasDerivAt_along hf x w
  simp only [h] at h1
  exact h1.unique (hasDerivAt_along hg y u)

/-- The derivative of a curve in a closed space is in the space. -/
theorem deriv_mem_of_closed {S : Submodule ℝ V} (hS : IsClosed (S : Set V)) {f : ℝ → V} {f' : V}
    {t : ℝ} (h : HasDerivAt f f' t) (hf : ∀ r, f r ∈ S) : f' ∈ S :=
  hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp h)
    (Filter.Eventually.of_forall fun r ↦ S.smul_mem _ (S.sub_mem (hf r) (hf t)))

end Lines

/-! ## Section 5. The field of a link and its divergence -/

section Flux

attribute [local irreducible] expMom linkMass linkMoment linkRadial linkRadialDer

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The logarithm of the density of a link** with the parameter `b`:
    `φ (b* v) - log ∫ exp (φ (b* g)) dg`. -/
def linkLog (φ : M →L[ℝ] ℝ) (ρ : G →* M) (p : M × M) : ℝ :=
  lpair φ p.1 p.2 - Real.log (linkMass φ ρ p.1)

/-- **THE FIELD OF A LINK** that carries the change `D` of its parameter `b`, along the direction
    `i`: with `s = φ (b* v)`
    `e⁻ˢ (∫₀¹ t² eᵗˢ dt φ (D* v eᵢ) - (2 φ (b* D) / Z(b)) C_b(s) φ (b* v eᵢ))`. -/
def linkFlux (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M) (i : Fin 3) (b D v : M) : ℝ :=
  Real.exp (-lpair φ b v) * (expMom 2 (lpair φ b v) * lpair φ D (v * e i) -
    2 * lpair φ b D / linkMass φ ρ b * (linkRadial φ ρ b (lpair φ b v) * lpair φ b (v * e i)))

variable {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem lpair_zero_right (b : M) : lpair φ b 0 = 0 := by
  unfold lpair
  rw [mul_zero, map_zero]

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem lpair_zero_left (v : M) : lpair φ 0 v = 0 := by
  unfold lpair
  rw [star_zero, zero_mul, map_zero]

omit [FiniteDimensional ℝ M] in
/-- The derivative of the pairing in both elements. -/
theorem fderiv_lpair (b v D w : M) :
    fderiv ℝ (fun p : M × M ↦ lpair φ p.1 p.2) (b, v) (D, w) =
      lpair φ D v + lpair φ b w := by
  have h1 : HasDerivAt (fun r : ℝ ↦ lpair φ (b + r • D) (v + r • w))
      (lpair φ D v + lpair φ b w) 0 := by
    have h2 : (fun r : ℝ ↦ lpair φ (b + r • D) (v + r • w)) = fun r ↦
        lpair φ b v + r * (lpair φ D v + lpair φ b w) + r ^ 2 * lpair φ D w :=
      funext fun r ↦ by
        have a : ∀ x y z : M, lpair φ x (y + z) = lpair φ x y + lpair φ x z := fun x y z ↦
          map_add (pairCLM φ x) y z
        rw [lpair_add_left, a, a, lpair_smul_left, lpair_smul_left, lpair_smul_right,
          lpair_smul_right]
        ring
    rw [h2]
    have h3 := ((hasDerivAt_id' (0 : ℝ)).mul_const (lpair φ D v + lpair φ b w)).const_add
      (lpair φ b v)
    refine (h3.add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (lpair φ D w))).congr_deriv ?_
    simp
  exact (hasDerivAt_along contDiff_lpair (b, v) (D, w)).unique h1

theorem contDiff_linkLog {ρ : G →* M} (hρ : Continuous ρ) : ContDiff ℝ ∞ (linkLog φ ρ) :=
  contDiff_lpair.sub (((contDiff_linkMass hρ).comp contDiff_fst).log fun p ↦
    (linkMass_pos hρ p.1).ne')

/-- The derivative of the logarithm of the density in both variables. -/
theorem fderiv_linkLog {ρ : G →* M} (hρ : Continuous ρ) (b v D w : M) :
    fderiv ℝ (linkLog φ ρ) (b, v) (D, w) =
      lpair φ D v + lpair φ b w - (linkMass φ ρ b)⁻¹ * fderiv ℝ (linkMass φ ρ) b D := by
  have h0 : HasFDerivAt (fun p : M × M ↦ Real.log (linkMass φ ρ p.1))
      (((linkMass φ ρ b)⁻¹ • fderiv ℝ (linkMass φ ρ) b).comp (ContinuousLinearMap.fst ℝ M M))
      (b, v) :=
    HasFDerivAt.comp (g := fun x ↦ Real.log (linkMass φ ρ x)) (b, v)
      ((hasFDerivAt_of_smooth (contDiff_linkMass hρ) b).log (linkMass_pos hρ b).ne')
      hasFDerivAt_fst
  have h1 := (hasFDerivAt_of_smooth (contDiff_lpair (φ := φ)) (b, v)).sub h0
  have h2 : fderiv ℝ (linkLog φ ρ) (b, v) (D, w) =
      fderiv ℝ (fun p : M × M ↦ lpair φ p.1 p.2) (b, v) (D, w) -
        (linkMass φ ρ b)⁻¹ * fderiv ℝ (linkMass φ ρ) b D := DFunLike.congr_fun h1.fderiv (D, w)
  rw [h2, fderiv_lpair]

/-- The derivative of the logarithm of the density in the variable of the link. -/
theorem fderiv_linkLog_right {ρ : G →* M} (hρ : Continuous ρ) (b v w : M) :
    fderiv ℝ (linkLog φ ρ) (b, v) (0, w) = lpair φ b w := by
  rw [fderiv_linkLog hρ, lpair_zero_left, zero_add, map_zero, mul_zero, sub_zero]

/-- The field of a link is a smooth function of the parameter, of its change and of the variable of
    the link. -/
theorem contDiff_linkFlux {ρ : G →* M} (hρ : Continuous ρ) (i : Fin 3) :
    ContDiff ℝ ∞ fun p : M × M × M ↦ linkFlux φ e ρ i p.1 p.2.1 p.2.2 := by
  have cb : ContDiff ℝ ∞ fun p : M × M × M ↦ p.1 := contDiff_fst
  have cD : ContDiff ℝ ∞ fun p : M × M × M ↦ p.2.1 := contDiff_fst.comp contDiff_snd
  have cv : ContDiff ℝ ∞ fun p : M × M × M ↦ p.2.2 := contDiff_snd.comp contDiff_snd
  have cve : ContDiff ℝ ∞ fun p : M × M × M ↦ p.2.2 * e i := cv.mul contDiff_const
  have hpair : ∀ {f g : M × M × M → M}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p ↦ lpair φ (f p) (g p) := fun hf hg ↦
    contDiff_lpair.comp (hf.prodMk hg)
  have hs := hpair cb cv
  have h1 : ContDiff ℝ ∞ fun p : M × M × M ↦
      expMom 2 (lpair φ p.1 p.2.2) * lpair φ p.2.1 (p.2.2 * e i) :=
    ((contDiff_expMom 2).comp hs).mul (hpair cD cve)
  have h2 : ContDiff ℝ ∞ fun p : M × M × M ↦ 2 * lpair φ p.1 p.2.1 / linkMass φ ρ p.1 :=
    (contDiff_const.mul (hpair cb cD)).div ((contDiff_linkMass hρ).comp cb) fun p ↦
      (linkMass_pos hρ p.1).ne'
  have h3 : ContDiff ℝ ∞ fun p : M × M × M ↦ linkRadial φ ρ p.1 (lpair φ p.1 p.2.2) :=
    (contDiff_linkRadial hρ).comp (cb.prodMk hs)
  have h4 : ContDiff ℝ ∞ fun p : M × M × M ↦ Real.exp (-lpair φ p.1 p.2.2) := hs.neg.exp
  have h5 : ContDiff ℝ ∞ fun p : M × M × M ↦
      linkRadial φ ρ p.1 (lpair φ p.1 p.2.2) * lpair φ p.1 (p.2.2 * e i) :=
    h3.mul (hpair cb cve)
  have h6 : ContDiff ℝ ∞ fun p : M × M × M ↦ expMom 2 (lpair φ p.1 p.2.2) *
      lpair φ p.2.1 (p.2.2 * e i) - 2 * lpair φ p.1 p.2.1 / linkMass φ ρ p.1 *
        (linkRadial φ ρ p.1 (lpair φ p.1 p.2.2) * lpair φ p.1 (p.2.2 * e i)) :=
    h1.sub (h2.mul h5)
  exact h4.mul h6

variable [SecondCountableTopology G]

/-- **The derivative of the logarithm of the density in the parameter of the link.** -/
theorem fderiv_linkLog_left (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ) {b D : M}
    (hb : b ∈ Q) (hD : D ∈ Q) (v : M) : fderiv ℝ (linkLog φ ρ) (b, v) (D, 0) =
      lpair φ D v - 2 * lpair φ b D * linkMoment φ ρ b / linkMass φ ρ b := by
  have hm : fderiv ℝ (linkMass φ ρ) b D = 2 * lpair φ b D * linkMoment φ ρ b := by
    have h1 := hasDerivAt_integral_link hρ.cont (u := 0)
      (f := fun p : ℝ × M ↦ Real.exp (lpair φ (b + p.1 • D) p.2))
      (contDiff_lpair.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
        contDiff_snd)).exp
      (f' := fun g ↦ lpair φ D (ρ g) * Real.exp (lpair φ b (ρ g))) fun g ↦ by
        have h2 : (fun r : ℝ ↦ Real.exp (lpair φ (b + r • D) (ρ g))) = fun r ↦
            Real.exp (lpair φ b (ρ g) + r * lpair φ D (ρ g)) := funext fun r ↦ by
          rw [lpair_add_left, lpair_smul_left]
        change HasDerivAt (fun r : ℝ ↦ Real.exp (lpair φ (b + r • D) (ρ g))) _ 0
        rw [h2]
        refine (((hasDerivAt_id' (0 : ℝ)).mul_const (lpair φ D (ρ g))).const_add
          (lpair φ b (ρ g))).exp.congr_deriv ?_
        rw [zero_mul, add_zero, one_mul, mul_comm]
    rw [integral_pair_mul_exp hq hρ hb hD] at h1
    refine (hasDerivAt_along (contDiff_linkMass hρ.cont) b D).unique ?_
    unfold linkMass
    exact h1
  rw [fderiv_linkLog hρ.cont, hm, lpair_zero_right, add_zero]
  ring

omit [StarModule ℝ M] [NormedStarGroup M] [FiniteDimensional ℝ M] in
/-- The derivative of a function times the weight `exp (-φ (b* v))` along a right move. -/
theorem rightDer_weighted {H : M → ℝ} (hH : ContDiff ℝ ∞ H) (b v x : M) :
    rightDer x (fun w ↦ Real.exp (-lpair φ b w) * H w) v +
      Real.exp (-lpair φ b v) * H v * lpair φ b (v * x) =
        Real.exp (-lpair φ b v) * rightDer x H v := by
  have e1 := linDer_mul_fun (F := fun w ↦ Real.exp (-lpair φ b w)) (H := H)
    (pairCLM φ b).contDiff.neg.exp hH (rightField x) v
  have e2 := linDer_exp_neg_fun (F := lpair φ b) (pairCLM φ b).contDiff (rightField x) v
  have e3 : linDer (rightField x) (lpair φ b) v = lpair φ b (v * x) :=
    DFunLike.congr_fun (hasFDerivAt_lpair b v).fderiv (v * x)
  rw [e2, e3] at e1
  unfold rightDer
  rw [e1]
  ring

omit [StarModule ℝ M] [NormedStarGroup M] [FiniteDimensional ℝ M] in
/-- The divergence of a combination of the two radial fields. -/
theorem sum_rightDer_combination (hq : QuatFrame φ e Q) {f g : ℝ → ℝ} {f' g' : ℝ} {b D v : M}
    (hb : b ∈ Q) (hD : D ∈ Q) (hv : v ∈ Q) (h1 : v * star v = 1) (cf : ContDiff ℝ ∞ f)
    (hf : HasDerivAt f f' (lpair φ b v)) (cg : ContDiff ℝ ∞ g)
    (hg : HasDerivAt g g' (lpair φ b v)) (q : ℝ) :
    ∑ i, rightDer (e i) (fun w ↦ f (lpair φ b w) * lpair φ D (w * e i) -
      q * (g (lpair φ b w) * lpair φ b (w * e i))) v =
      f' * (2 * lpair φ b D - lpair φ b v * lpair φ D v) - 3 * f (lpair φ b v) * lpair φ D v -
        q * (g' * (2 * lpair φ b b - lpair φ b v * lpair φ b v) -
          3 * g (lpair φ b v) * lpair φ b v) := by
  have cp : ∀ (X : M) (i : Fin 3), ContDiff ℝ ∞ fun w : M ↦ lpair φ X (w * e i) :=
    fun X i ↦ ((pairCLM φ X).comp (rightField (e i))).contDiff
  have c1 : ∀ i, ContDiff ℝ ∞ fun w : M ↦ f (lpair φ b w) * lpair φ D (w * e i) := fun i ↦
    (cf.comp (pairCLM φ b).contDiff).mul (cp D i)
  have c2 : ∀ i, ContDiff ℝ ∞ fun w : M ↦ g (lpair φ b w) * lpair φ b (w * e i) := fun i ↦
    (cg.comp (pairCLM φ b).contDiff).mul (cp b i)
  have c3 : ∀ i, ContDiff ℝ ∞ fun w : M ↦ q * (g (lpair φ b w) * lpair φ b (w * e i)) :=
    fun i ↦ contDiff_const.mul (c2 i)
  have h2 : ∀ i, rightDer (e i) (fun w ↦ f (lpair φ b w) * lpair φ D (w * e i) -
      q * (g (lpair φ b w) * lpair φ b (w * e i))) v =
        rightDer (e i) (fun w ↦ f (lpair φ b w) * lpair φ D (w * e i)) v -
          q * rightDer (e i) (fun w ↦ g (lpair φ b w) * lpair φ b (w * e i)) v := fun i ↦ by
    have e1 := linDer_sub_fun (c1 i) (c3 i) (rightField (e i)) v
    rw [linDer_const_mul_fun (c2 i) q (rightField (e i)) v] at e1
    exact e1
  simp only [h2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rightDer_pair_term hq hb hD hv h1 cf hf,
    sum_rightDer_pair_term hq hb hb hv h1 cg hg]

/-- The algebra of the divergence of the field of a link. -/
theorem flux_algebra {s m₂ m₃ C C' Z ζ bb bD Dv E E' q : ℝ} (hE : E' * E = 1)
    (hm : s * m₃ + 3 * m₂ = E) (hC : (2 * bb - s ^ 2) * C' - 3 * s * C = Z * m₃ - ζ * E)
    (hq : q * Z = 2 * bD) :
    E' * (m₃ * (2 * bD - s * Dv) - 3 * m₂ * Dv - q * (C' * (2 * bb - s * s) - 3 * C * s)) =
      -(Dv - q * ζ) := by
  linear_combination (q * ζ - Dv) * hE - E' * m₃ * hq - E' * Dv * hm - E' * q * hC

/-- **THE DIVERGENCE OF THE FIELD OF A LINK AGAINST THE DENSITY OF THE LINK IS MINUS THE DERIVATIVE
    OF THE LOGARITHM OF THE DENSITY** along the change `D` of the parameter, at every unit of the
    frame: the field carries the change of the kernel. -/
theorem linkFlux_equation (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ) {b D v : M}
    (hb : b ∈ Q) (hD : D ∈ Q) (hv : v ∈ Q) (h1 : v * star v = 1) :
    ∑ i, (rightDer (e i) (linkFlux φ e ρ i b D) v +
      linkFlux φ e ρ i b D v * lpair φ b (v * e i)) =
        -fderiv ℝ (linkLog φ ρ) (b, v) (D, 0) := by
  have cR : ContDiff ℝ ∞ (linkRadial φ ρ b) :=
    (contDiff_linkRadial hρ.cont).comp (contDiff_prodMk_right b)
  have cH : ∀ i, ContDiff ℝ ∞ fun w : M ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i) -
      2 * lpair φ b D / linkMass φ ρ b *
        (linkRadial φ ρ b (lpair φ b w) * lpair φ b (w * e i)) := fun i ↦ by
    have c1 : ContDiff ℝ ∞ fun w : M ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i) :=
      ((contDiff_expMom 2).comp (pairCLM φ b).contDiff).mul
        ((pairCLM φ D).comp (rightField (e i))).contDiff
    have c2 : ContDiff ℝ ∞ fun w : M ↦ linkRadial φ ρ b (lpair φ b w) * lpair φ b (w * e i) :=
      (cR.comp (pairCLM φ b).contDiff).mul ((pairCLM φ b).comp (rightField (e i))).contDiff
    exact c1.sub (contDiff_const.mul c2)
  have h2 : ∀ i, rightDer (e i) (linkFlux φ e ρ i b D) v +
      linkFlux φ e ρ i b D v * lpair φ b (v * e i) = Real.exp (-lpair φ b v) *
        rightDer (e i) (fun w ↦ expMom 2 (lpair φ b w) * lpair φ D (w * e i) -
          2 * lpair φ b D / linkMass φ ρ b *
            (linkRadial φ ρ b (lpair φ b w) * lpair φ b (w * e i))) v := fun i ↦
    rightDer_weighted (cH i) b v (e i)
  simp only [h2]
  rw [← Finset.mul_sum, sum_rightDer_combination hq hb hD hv h1 (contDiff_expMom 2)
    (hasDerivAt_expMom 2 _) cR (hasDerivAt_linkRadial hρ.cont b _),
    fderiv_linkLog_left hq hρ hb hD v]
  have h3 := linkRadial_equation hq hρ hb (lpair φ b v)
  have h4 := expMom_equation 2 (lpair φ b v)
  have h5 : 2 * lpair φ b D / linkMass φ ρ b * linkMass φ ρ b = 2 * lpair φ b D :=
    div_mul_cancel₀ _ (linkMass_pos hρ.cont b).ne'
  have h6 : 2 * lpair φ b D * linkMoment φ ρ b / linkMass φ ρ b =
      2 * lpair φ b D / linkMass φ ρ b * linkMoment φ ρ b := by ring
  have h7 : Real.exp (-lpair φ b v) * Real.exp (lpair φ b v) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h8 : lpair φ b v * expMom 3 (lpair φ b v) + 3 * expMom 2 (lpair φ b v) =
      Real.exp (lpair φ b v) := by
    rw [← h4]
    norm_num
  rw [h6]
  exact flux_algebra h7 h8 h3 h5

end Flux

/-! ## Section 6. Means of the joint potential: the derivative in the parameter alone -/

section Means

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
/-- A mean reads the function at the values of the law alone. -/
theorem paramMean_congr {P Q R : E × F → ℝ} {v : E} (h : ∀ ξ, Q (v, ι ξ) = R (v, ι ξ)) :
    paramMean μ ι P Q v = paramMean μ ι P R v := by
  unfold paramMean
  rw [show (fun ξ ↦ Q (v, ι ξ)) = fun ξ ↦ R (v, ι ξ) from funext h]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [SecondCountableTopology Ω] in
theorem paramMean_sub (hι : Continuous ι) {P Q R : E × F → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hR : Continuous R) (v : E) :
    paramMean μ ι P (fun z ↦ Q z - R z) v = paramMean μ ι P Q v - paramMean μ ι P R v := by
  have h := paramMean_add (μ := μ) hι hP (hQ.sub hR) hR v
  have e : (fun z ↦ (Q - R) z + R z) = Q := funext fun z ↦ sub_add_cancel (Q z) (R z)
  rw [e] at h
  exact eq_sub_of_add_eq h.symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [SecondCountableTopology Ω] in
theorem paramMean_sum {α : Type*} (hι : Continuous ι) (s : Finset α) {P : E × F → ℝ}
    {Q : α → E × F → ℝ} (hP : Continuous P) (hQ : ∀ i, Continuous (Q i)) (v : E) :
    paramMean μ ι P (fun z ↦ ∑ i ∈ s, Q i z) v = ∑ i ∈ s, paramMean μ ι P (Q i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold paramMean potMean
    simp only [mul_zero, integral_zero, zero_div]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [paramMean_add hι hP (hQ i) (continuous_finsetSum s fun j _ ↦ hQ j), ih]

/-- **The derivative of a mean and of its free energy along a lift, in the form of a divergence**:
    the derivative of the mean less the mean times the derivative of the free energy is the mean of
    the joint derivative of the function less the function times the joint derivative of the
    potential. -/
theorem linDer_paramMean_sub (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (v : E) :
    linDer B (paramMean μ ι P Q) v - paramMean μ ι P Q v * linDer B (paramFree μ ι P) v =
      paramMean μ ι P
        (fun z ↦ linDer (B.prodMap A) Q z - Q z * linDer (B.prodMap A) P z) v := by
  have c1 := (contDiff_linDer hQ (B.prodMap A)).continuous
  have c2 := (contDiff_linDer hP (B.prodMap A)).continuous
  rw [linDer_paramMean hι hA B hP hQ, linDer_paramFree hι hA B hP,
    paramMean_sub (R := fun z ↦ Q z * linDer (B.prodMap A) P z) hι hP.continuous c1
      (hQ.continuous.mul c2)]
  unfold paramCov
  ring

/-- **A field along which the law has no mean derivative gives a divergence of mean zero.** -/
theorem paramMean_div_eq_zero (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    {P Q : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (v : E) :
    paramMean μ ι P (fun z ↦ linDer ((0 : E →L[ℝ] E).prodMap A) Q z -
      Q z * linDer ((0 : E →L[ℝ] E).prodMap A) P z) v = 0 := by
  have h := linDer_paramMean_sub hι hA (0 : E →L[ℝ] E) hP hQ v
  have h0 : ∀ H : E → ℝ, linDer (0 : E →L[ℝ] E) H v = 0 := fun H ↦ map_zero (fderiv ℝ H v)
  rw [h0, h0, mul_zero, sub_zero] at h
  exact h.symm

/-- **The derivative of a free energy in any direction of the parameter** is the mean of the
    derivative of the potential in that direction. -/
theorem fderiv_paramFree (hι : Continuous ι) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (v w : E) :
    fderiv ℝ (paramFree μ ι P) v w = paramMean μ ι P (fun z ↦ fderiv ℝ P z (w, 0)) v := by
  have hE : ContDiff ℝ ∞ fun z ↦ Real.exp (-P z) := hP.neg.exp
  have hz : 0 < ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ := potInt_pos μ (bddMeas_param hι hP.continuous v)
  have h1 := ((hasFDerivAt_integral_param μ hι hE v).log hz.ne').neg
  have h2 : fderiv ℝ (paramFree μ ι P) v = -((∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ)⁻¹ •
      ∫ ξ, firstPartial (fun z ↦ Real.exp (-P z)) (v, ι ξ) ∂μ) := h1.fderiv
  have hc : Continuous fun ξ ↦ firstPartial (fun z ↦ Real.exp (-P z)) (v, ι ξ) :=
    (firstPartial_smooth hE).continuous.comp (continuous_const.prodMk hι)
  have h3 : ∀ ξ, firstPartial (fun z ↦ Real.exp (-P z)) (v, ι ξ) w =
      -(Real.exp (-P (v, ι ξ)) * fderiv ℝ P (v, ι ξ) (w, 0)) := fun ξ ↦ by
    have h4 : HasFDerivAt (fun z ↦ Real.exp (-P z))
        (Real.exp (-P (v, ι ξ)) • -fderiv ℝ P (v, ι ξ)) (v, ι ξ) :=
      (hasFDerivAt_of_smooth hP (v, ι ξ)).neg.exp
    change fderiv ℝ (fun z ↦ Real.exp (-P z)) (v, ι ξ) (w, 0) = _
    rw [h4.fderiv]
    exact mul_neg _ _
  rw [h2]
  change -((∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ)⁻¹ *
    (∫ ξ, firstPartial (fun z ↦ Real.exp (-P z)) (v, ι ξ) ∂μ) w) = _
  rw [ContinuousLinearMap.integral_apply (integrable_comp_compact μ hc)]
  simp only [h3, integral_neg]
  unfold paramMean potMean
  rw [mul_neg, neg_neg, inv_mul_eq_div]

end Means

/-! ## Section 7. The potential, the field and the remainder after a block step -/

section Step

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] {J K : Type} [Fintype J] [Fintype K]

/-- The direction `i` at the link `j`, with the parameter held. -/
def dirAt [DecidableEq J] (e : Fin 3 → M) (j : J) (i : Fin 3) : ℝ × (J → M) :=
  (0, Pi.single j (e i))

/-- **The divergence of a field of tangent vectors against a potential**: the field at the link `j`
    is `∑ᵢ Y j i eᵢ`, moved from the right. -/
def fieldDiv [DecidableEq J] (e : Fin 3 → M) (F : ℝ × (J → M) → ℝ) (Y : J → Fin 3 → ℝ × (J → M) → ℝ)
    (x : ℝ × (J → M)) : ℝ :=
  ∑ j, ∑ i, (rightDer (dirAt e j i) (Y j i) x - Y j i x * rightDer (dirAt e j i) F x)

/-- **A POTENTIAL WHOSE CHANGE WITH THE PARAMETER IS THE DIVERGENCE OF A FIELD PLUS A REMAINDER**,
    at every field of the group. With the remainder zero the weights `exp (-F t)` are the images of
    one another under the flow of the field: a change of the variables. -/
structure CarriesChange [DecidableEq J] (e : Fin 3 → M) {G : Type*} [Group G] (ρ : G →* M)
    (F : ℝ × (J → M) → ℝ) (Y : J → Fin 3 → ℝ × (J → M) → ℝ) (R : ℝ × (J → M) → ℝ) : Prop where
  smooth : ∀ j i, ContDiff ℝ ∞ (Y j i)
  rest : ContDiff ℝ ∞ R
  eq : ∀ (t : ℝ) (U : J → G), fderiv ℝ F (t, fun j ↦ ρ (U j)) (1, 0) =
    fieldDiv e F Y (t, fun j ↦ ρ (U j)) + R (t, fun j ↦ ρ (U j))

/-- **A smooth family of block averages** that takes the fields with values in the frame to fields
    with values in the frame. -/
structure FrameAverage (Q : Submodule ℝ M) (b : ℝ × (J → M) → K → M) : Prop where
  smooth : ContDiff ℝ ∞ b
  mem : ∀ (t : ℝ) (U : J → M), (∀ j, U j ∈ Q) → ∀ ℓ, b (t, U) ℓ ∈ Q

/-- **The velocity of the block averages** when the parameter moves with the speed one and the fine
    field along the field `Y`. -/
def avgVelocity (e : Fin 3 → M) (b : ℝ × (J → M) → K → M) (Y : J → Fin 3 → ℝ × (J → M) → ℝ)
    (x : ℝ × (J → M)) : K → M :=
  fderiv ℝ b x (1, fun j ↦ x.2 j * ∑ i, Y j i x • e i)

/-- The parameter and the fine field of a point of the joint space. -/
def fineCLM : ((ℝ × (K → M)) × (J → M)) →L[ℝ] ℝ × (J → M) :=
  ((ContinuousLinearMap.fst ℝ ℝ (K → M)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (K → M)) (J → M))).prod
    (ContinuousLinearMap.snd ℝ (ℝ × (K → M)) (J → M))

/-- The velocity of the averages is the derivative in the parameter plus the sum of the derivatives
    along the directions of the links, each times the value of the field. -/
theorem velocity_direction [DecidableEq J] (e : Fin 3 → M) (Y : J → Fin 3 → ℝ × (J → M) → ℝ)
    (x : ℝ × (J → M)) : ((1, fun j ↦ x.2 j * ∑ i, Y j i x • e i) : ℝ × (J → M)) =
      (1, 0) + ∑ j, ∑ i, Y j i x • (x * dirAt e j i) := by
  have h1 : (∑ j, ∑ i, Y j i x • (x * dirAt e j i)).1 = 0 := by
    rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change Y j i x • (x.1 * 0) = 0
    rw [mul_zero, smul_zero]
  have h2 : (∑ j, ∑ i, Y j i x • (x * dirAt e j i)).2 =
      fun j ↦ x.2 j * ∑ i, Y j i x • e i := by
    funext k
    rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Prod.snd_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Y k i x • (x.2 k * (Pi.single k (e i) : J → M) k) = x.2 k * Y k i x • e i
      rw [Pi.single_eq_same, mul_smul_comm]
    · intro j _ hj
      rw [Prod.snd_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change Y j i x • (x.2 k * (Pi.single j (e i) : J → M) k) = 0
      rw [Pi.single_eq_of_ne (Ne.symm hj), mul_zero, smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, h1, add_zero]
  · rw [Prod.snd_add, h2, zero_add]

variable [StarRing M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The joint potential of a block step** with the block averages `b`: the fine potential less the
    logarithms of the densities of the coarse links. -/
def avgStepPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ℝ × (J → M) → K → M) (F : ℝ × (J → M) → ℝ)
    (z : (ℝ × (K → M)) × (J → M)) : ℝ :=
  F (z.1.1, z.2) - ∑ ℓ, linkLog φ ρ (b (z.1.1, z.2) ℓ, z.1.2 ℓ)

/-- **The potential after the block step**, as a function of the parameter and of the coarse
    field. -/
def avgStepFree (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ℝ × (J → M) → K → M) (F : ℝ × (J → M) → ℝ) :
    ℝ × (K → M) → ℝ :=
  paramFree (Measure.pi fun _ : J ↦ probHaar G) (fun U j ↦ ρ (U j)) (avgStepPot φ ρ b F)

/-- **THE FIELD AFTER THE BLOCK STEP**: at the coarse link `ℓ` the mean, under the joint weight with
    the coarse field held, of the field of the link for the velocity of its block average. -/
def carriedFlux (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M) (b : ℝ × (J → M) → K → M)
    (F : ℝ × (J → M) → ℝ) (Y : J → Fin 3 → ℝ × (J → M) → ℝ) (ℓ : K) (i : Fin 3) :
    ℝ × (K → M) → ℝ :=
  paramMean (Measure.pi fun _ : J ↦ probHaar G) (fun U j ↦ ρ (U j)) (avgStepPot φ ρ b F) fun z ↦
    linkFlux φ e ρ i (b (z.1.1, z.2) ℓ) (avgVelocity e b Y (z.1.1, z.2) ℓ) (z.1.2 ℓ)

/-- **The remainder after the block step**: its mean with the coarse field held. -/
def carriedRest (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ℝ × (J → M) → K → M) (F R : ℝ × (J → M) → ℝ) :
    ℝ × (K → M) → ℝ :=
  paramMean (Measure.pi fun _ : J ↦ probHaar G) (fun U j ↦ ρ (U j)) (avgStepPot φ ρ b F) fun z ↦
    R (z.1.1, z.2)

variable [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem contDiff_coarse (ℓ : K) : ContDiff ℝ ∞ fun z : (ℝ × (K → M)) × (J → M) ↦ z.1.2 ℓ :=
  (contDiff_apply ℝ (fun _ : K ↦ M) ℓ).comp (contDiff_snd.comp contDiff_fst)

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem contDiff_average {b : ℝ × (J → M) → K → M} (hb : ContDiff ℝ ∞ b) (ℓ : K) :
    ContDiff ℝ ∞ fun z : (ℝ × (K → M)) × (J → M) ↦ b (z.1.1, z.2) ℓ :=
  (contDiff_apply ℝ (fun _ : K ↦ M) ℓ).comp (hb.comp (fineCLM (M := M) (J := J) (K := K)).contDiff)

theorem contDiff_avgStepPot {ρ : G →* M} (hρ : Continuous ρ) {b : ℝ × (J → M) → K → M}
    (hb : ContDiff ℝ ∞ b) {F : ℝ × (J → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (avgStepPot φ ρ b F) :=
  (hF.comp (fineCLM (M := M) (J := J) (K := K)).contDiff).sub (ContDiff.sum fun ℓ _ ↦
    (contDiff_linkLog hρ).comp ((contDiff_average hb ℓ).prodMk (contDiff_coarse ℓ)))

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem contDiff_avgVelocity {b : ℝ × (J → M) → K → M} (hb : ContDiff ℝ ∞ b)
    {Y : J → Fin 3 → ℝ × (J → M) → ℝ} (hY : ∀ j i, ContDiff ℝ ∞ (Y j i)) :
    ContDiff ℝ ∞ (avgVelocity e b Y) := by
  refine (hb.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.prodMk ?_)
  refine contDiff_pi.mpr fun j ↦ ((contDiff_apply ℝ (fun _ : J ↦ M) j).comp contDiff_snd).mul ?_
  exact ContDiff.sum fun i _ ↦ (hY j i).smul contDiff_const

/-- The integrand of the field after the step is smooth. -/
theorem contDiff_carriedIntegrand {ρ : G →* M} (hρ : Continuous ρ) {b : ℝ × (J → M) → K → M}
    (hb : ContDiff ℝ ∞ b) {Y : J → Fin 3 → ℝ × (J → M) → ℝ}
    (hY : ∀ j i, ContDiff ℝ ∞ (Y j i)) (ℓ : K) (i : Fin 3) :
    ContDiff ℝ ∞ fun z : (ℝ × (K → M)) × (J → M) ↦
      linkFlux φ e ρ i (b (z.1.1, z.2) ℓ) (avgVelocity e b Y (z.1.1, z.2) ℓ) (z.1.2 ℓ) :=
  (contDiff_linkFlux hρ i).comp ((contDiff_average hb ℓ).prodMk
    ((contDiff_average (contDiff_avgVelocity hb hY) ℓ).prodMk (contDiff_coarse ℓ)))

/-- **The potential after the step is a smooth function.** -/
theorem contDiff_avgStepFree [SecondCountableTopology G] {ρ : G →* M} (hρ : Continuous ρ)
    {b : ℝ × (J → M) → K → M} (hb : ContDiff ℝ ∞ b) {F : ℝ × (J → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (avgStepFree φ ρ b F) :=
  contDiff_paramFree (continuous_pi fun j ↦ hρ.comp (continuous_apply j))
    (contDiff_avgStepPot hρ hb hF)

/-- **The derivative of the joint potential** in every direction. -/
theorem fderiv_avgStepPot {ρ : G →* M} (hρ : Continuous ρ) {b : ℝ × (J → M) → K → M}
    (hb : ContDiff ℝ ∞ b) {F : ℝ × (J → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (z : (ℝ × (K → M)) × (J → M)) (s : ℝ) (X : K → M) (W : J → M) :
    fderiv ℝ (avgStepPot φ ρ b F) z ((s, X), W) = fderiv ℝ F (z.1.1, z.2) (s, W) -
      ∑ ℓ, fderiv ℝ (linkLog φ ρ) (b (z.1.1, z.2) ℓ, z.1.2 ℓ)
        (fderiv ℝ b (z.1.1, z.2) (s, W) ℓ, X ℓ) := by
  have h1 := hasDerivAt_along (contDiff_avgStepPot (φ := φ) hρ hb hF) z ((s, X), W)
  have a1 := hasDerivAt_along hF (z.1.1, z.2) (s, W)
  have a2 : ∀ ℓ, HasDerivAt (fun r : ℝ ↦
      linkLog φ ρ (b ((z.1.1, z.2) + r • (s, W)) ℓ, z.1.2 ℓ + r • X ℓ))
      (fderiv ℝ (linkLog φ ρ) (b (z.1.1, z.2) ℓ, z.1.2 ℓ)
        (fderiv ℝ b (z.1.1, z.2) (s, W) ℓ, X ℓ)) 0 := fun ℓ ↦ by
    have b1 : HasDerivAt (fun r : ℝ ↦ b ((z.1.1, z.2) + r • (s, W)) ℓ)
        (fderiv ℝ b (z.1.1, z.2) (s, W) ℓ) 0 :=
      hasDerivAt_pi.mp (hasDerivAt_along hb (z.1.1, z.2) (s, W)) ℓ
    have b3 : HasFDerivAt (linkLog φ ρ)
        (fderiv ℝ (linkLog φ ρ) (b (z.1.1, z.2) ℓ, z.1.2 ℓ))
        (b ((z.1.1, z.2) + (0 : ℝ) • (s, W)) ℓ, z.1.2 ℓ + (0 : ℝ) • X ℓ) := by
      rw [zero_smul, zero_smul, add_zero, add_zero]
      exact hasFDerivAt_of_smooth (contDiff_linkLog hρ) _
    exact b3.comp_hasDerivAt 0 (b1.prodMk (hasDerivAt_line (z.1.2 ℓ) (X ℓ)))
  exact h1.unique (a1.sub (HasDerivAt.fun_sum fun ℓ _ ↦ a2 ℓ))

end Step

/-! ## Section 8. One block step carries a change of the fine potential to a change of the coarse
potential -/

section Carry

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M]
  {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

omit [NormedStarGroup M] [StarModule ℝ M] in
/-- The mean of the derivative along the right move of one link is zero. -/
theorem lawInvariant_link {ρ : G →* M} (hρ : QuatHom e Q ρ) (j : J) (i : Fin 3) :
    LawInvariant (Measure.pi fun _ : J ↦ probHaar G) (fun (U : J → G) k ↦ ρ (U k))
      (rightField (Pi.single j (e i) : J → M)) := by
  obtain ⟨gam, hg⟩ := hρ.move i
  have h := lawInvariant_haar (∅ : Finset J) hρ.cont (L := 0) (R := Pi.single j (e i))
    (fun k hk ↦ absurd hk (Finset.notMem_empty k)) (lam := fun _ _ ↦ 1)
    (gam := fun t k ↦ if k = j then gam t else 1)
    (fun t k ↦ by rw [map_one, Pi.zero_apply, smul_zero, NormedSpace.exp_zero]) (fun t k ↦ by
      by_cases hk : k = j
      · subst hk
        rw [ite_eq_left rfl, hg, Pi.single_eq_same]
      · rw [ite_eq_right hk, map_one, Pi.single_eq_of_ne hk, smul_zero, NormedSpace.exp_zero])
  have h2 : unitOn (∅ : Finset J) ρ = fun (U : J → G) k ↦ ρ (U k) := by
    funext U k
    unfold unitOn
    simp only [Finset.notMem_empty, ↓reduceIte]
  rw [h2] at h
  refine lawInvariant_congr (fun U ↦ ?_) h
  change (0 : J → M) * _ + _ = _
  rw [zero_mul, zero_add]
  rfl

/-- **The change of the logarithms of the densities of all coarse links** with the fine field and
    the parameter, at the coarse field `V`, as a linear map. -/
def logChange (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ℝ × (J → M) → K → M) (x : ℝ × (J → M))
    (V : K → M) : ℝ × (J → M) →ₗ[ℝ] ℝ where
  toFun w := ∑ ℓ, fderiv ℝ (linkLog φ ρ) (b x ℓ, V ℓ) (fderiv ℝ b x w ℓ, 0)
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← map_add, map_add, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' c w := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← smul_eq_mul, ← map_smul, map_smul, Prod.smul_mk, smul_zero]
    rfl

/-- The divergence of the field of the coarse link `ℓ` against the joint potential. -/
def coarseDiv (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M) (b : ℝ × (J → M) → K → M)
    (F : ℝ × (J → M) → ℝ) (Y : J → Fin 3 → ℝ × (J → M) → ℝ) (ℓ : K) (i : Fin 3)
    (z : (ℝ × (K → M)) × (J → M)) : ℝ :=
  rightDer (dirAt e ℓ i, 0) (fun p : (ℝ × (K → M)) × (J → M) ↦
      linkFlux φ e ρ i (b (p.1.1, p.2) ℓ) (avgVelocity e b Y (p.1.1, p.2) ℓ) (p.1.2 ℓ)) z -
    linkFlux φ e ρ i (b (z.1.1, z.2) ℓ) (avgVelocity e b Y (z.1.1, z.2) ℓ) (z.1.2 ℓ) *
      rightDer (dirAt e ℓ i, 0) (avgStepPot φ ρ b F) z

/-- The divergence of the fine field at the link `j` against the joint potential. -/
def fineDiv (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M) (b : ℝ × (J → M) → K → M)
    (F : ℝ × (J → M) → ℝ) (Y : J → Fin 3 → ℝ × (J → M) → ℝ) (j : J) (i : Fin 3)
    (z : (ℝ × (K → M)) × (J → M)) : ℝ :=
  rightDer (0, Pi.single j (e i)) (fun p : (ℝ × (K → M)) × (J → M) ↦ Y j i (p.1.1, p.2)) z -
    Y j i (z.1.1, z.2) * rightDer (0, Pi.single j (e i)) (avgStepPot φ ρ b F) z

/-- **THE POINTWISE EQUATION OF A BLOCK STEP.** At a point of the joint space whose fields have
    their values in the group: the derivative of the joint potential in the parameter is the
    divergence of the fields of the coarse links against the joint potential, plus the remainder,
    plus the divergence of the fine field against the JOINT potential. -/
theorem pointwise_equation (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b : ℝ × (J → M) → K → M} (hb : FrameAverage Q b) {F : ℝ × (J → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) {Y : J → Fin 3 → ℝ × (J → M) → ℝ} {R : ℝ × (J → M) → ℝ}
    (h : CarriesChange e ρ F Y R) (t : ℝ) (g : K → G) (u : J → G) :
    fderiv ℝ (avgStepPot φ ρ b F) ((t, fun ℓ ↦ ρ (g ℓ)), fun j ↦ ρ (u j)) ((1, 0), 0) =
      (∑ ℓ, ∑ i, coarseDiv φ e ρ b F Y ℓ i ((t, fun ℓ ↦ ρ (g ℓ)), fun j ↦ ρ (u j))) +
        (R (t, fun j ↦ ρ (u j)) +
          ∑ j, ∑ i, fineDiv φ e ρ b F Y j i ((t, fun ℓ ↦ ρ (g ℓ)), fun j ↦ ρ (u j))) := by
  set V : K → M := fun ℓ ↦ ρ (g ℓ) with hV
  set U : J → M := fun j ↦ ρ (u j) with hU
  set x : ℝ × (J → M) := (t, U) with hx
  set z : (ℝ × (K → M)) × (J → M) := ((t, V), U) with hz
  set P := avgStepPot φ ρ b F with hP
  set L := logChange φ ρ b x V with hL
  have hbx : ∀ ℓ, b x ℓ ∈ Q := fun ℓ ↦ hb.mem t U (fun j ↦ hρ.quat (u j)) ℓ
  have hDx : ∀ ℓ, avgVelocity e b Y x ℓ ∈ Q := fun ℓ ↦ by
    refine deriv_mem_of_closed (t := 0) (Submodule.closed_of_finiteDimensional Q)
      (f := fun r : ℝ ↦ b (x + r • (1, fun j ↦ U j * ∑ i, Y j i x • e i)) ℓ)
      (hasDerivAt_pi.mp (hasDerivAt_along hb.smooth x _) ℓ) fun r ↦ ?_
    refine hb.mem (t + r • 1) (U + r • fun j ↦ U j * ∑ i, Y j i x • e i) (fun j ↦ ?_) ℓ
    exact Q.add_mem (hρ.quat (u j)) (Q.smul_mem r (hq.mul (hρ.quat (u j))
      (Q.sum_mem fun i _ ↦ Q.smul_mem _ (hq.dir i))))
  have dP : ∀ (s : ℝ) (W : J → M), fderiv ℝ P z ((s, 0), W) = fderiv ℝ F x (s, W) - L (s, W) :=
    fun s W ↦ fderiv_avgStepPot hρ.cont hb.smooth hF z s 0 W
  -- the coarse links
  have hc : ∀ ℓ i, rightDer (dirAt e ℓ i, 0) P z = -lpair φ (b x ℓ) (V ℓ * e i) := fun ℓ i ↦ by
    have e1 : z * ((dirAt e ℓ i, 0) : (ℝ × (K → M)) × (J → M)) =
        ((0, V * Pi.single ℓ (e i)), 0) := by
      refine Prod.ext (Prod.ext ?_ rfl) ?_
      · exact mul_zero t
      · exact mul_zero U
    rw [rightDer_apply, e1]
    refine (fderiv_avgStepPot hρ.cont hb.smooth hF z 0 (V * Pi.single ℓ (e i)) 0).trans ?_
    have e2 : ((0, 0) : ℝ × (J → M)) = 0 := rfl
    rw [e2, map_zero, map_zero, zero_sub, neg_inj, Finset.sum_eq_single ℓ]
    · refine (fderiv_linkLog_right hρ.cont (b x ℓ) (V ℓ) _).trans ?_
      rw [Pi.mul_apply, Pi.single_eq_same]
    · intro k _ hk
      refine (fderiv_linkLog_right hρ.cont (b x k) (V k) _).trans ?_
      rw [Pi.mul_apply, Pi.single_eq_of_ne hk, mul_zero, lpair_zero_right]
    · exact fun hn ↦ absurd (Finset.mem_univ ℓ) hn
  have hf : ∀ ℓ i, rightDer (dirAt e ℓ i, 0) (fun p : (ℝ × (K → M)) × (J → M) ↦
      linkFlux φ e ρ i (b (p.1.1, p.2) ℓ) (avgVelocity e b Y (p.1.1, p.2) ℓ) (p.1.2 ℓ)) z =
        rightDer (e i) (linkFlux φ e ρ i (b x ℓ) (avgVelocity e b Y x ℓ)) (V ℓ) := fun ℓ i ↦ by
    have c1 := contDiff_carriedIntegrand (φ := φ) (e := e) hρ.cont hb.smooth h.smooth ℓ i
    have c2 : ContDiff ℝ ∞ (linkFlux φ e ρ i (b x ℓ) (avgVelocity e b Y x ℓ)) :=
      (contDiff_linkFlux (φ := φ) (e := e) hρ.cont i).comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    refine fderiv_eq_of_line c1 c2 fun r ↦ ?_
    have e1 : z + r • (z * ((dirAt e ℓ i, 0) : (ℝ × (K → M)) × (J → M))) =
        ((t, V + r • (V * Pi.single ℓ (e i))), U) := by
      refine Prod.ext (Prod.ext ?_ rfl) ?_
      · change t + r • (t * 0) = t
        rw [mul_zero, smul_zero, add_zero]
      · change U + r • (U * 0) = U
        rw [mul_zero, smul_zero, add_zero]
    have e3 : (V + r • (V * Pi.single ℓ (e i)) : K → M) ℓ = V ℓ + r • (V ℓ * e i) := by
      rw [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_eq_same]
    have e4 : ∀ p : (ℝ × (K → M)) × (J → M),
        p = ((t, V + r • (V * Pi.single ℓ (e i))), U) →
        linkFlux φ e ρ i (b (p.1.1, p.2) ℓ) (avgVelocity e b Y (p.1.1, p.2) ℓ) (p.1.2 ℓ) =
          linkFlux φ e ρ i (b x ℓ) (avgVelocity e b Y x ℓ) (V ℓ + r • (V ℓ * e i)) := by
      rintro p rfl
      exact congrArg (linkFlux φ e ρ i (b x ℓ) (avgVelocity e b Y x ℓ)) e3
    exact e4 _ e1
  have hcoarse : (∑ ℓ, ∑ i, coarseDiv φ e ρ b F Y ℓ i z) =
        -L (1, fun j ↦ U j * ∑ i, Y j i x • e i) := by
    change _ = -∑ ℓ, fderiv ℝ (linkLog φ ρ) (b x ℓ, V ℓ)
      (fderiv ℝ b x (1, fun j ↦ U j * ∑ i, Y j i x • e i) ℓ, 0)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (linkFlux_equation hq hρ (hbx ℓ) (hDx ℓ) (hρ.quat (g ℓ)) (hρ.unit (g ℓ)))
    unfold coarseDiv
    rw [hc, hf, mul_neg, sub_neg_eq_add]
    rfl
  -- the fine links
  have hfine : ∀ j i, fineDiv φ e ρ b F Y j i z =
        rightDer (dirAt e j i) (Y j i) x - Y j i x * rightDer (dirAt e j i) F x +
          Y j i x * L (x * dirAt e j i) := fun j i ↦ by
    have e1 : z * ((0, Pi.single j (e i)) : (ℝ × (K → M)) × (J → M)) =
        ((0, 0), U * Pi.single j (e i)) := by
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · exact mul_zero t
      · exact mul_zero V
    have e2 : x * dirAt e j i = (0, U * Pi.single j (e i)) :=
      Prod.ext (mul_zero t) rfl
    have e3 : rightDer (0, Pi.single j (e i))
        (fun p : (ℝ × (K → M)) × (J → M) ↦ Y j i (p.1.1, p.2)) z =
          rightDer (dirAt e j i) (Y j i) x :=
      fderiv_eq_of_line ((h.smooth j i).comp (fineCLM (M := M) (J := J) (K := K)).contDiff)
        (h.smooth j i) fun r ↦ rfl
    have e4 : rightDer (0, Pi.single j (e i)) P z =
        rightDer (dirAt e j i) F x - L (x * dirAt e j i) := by
      rw [rightDer_apply, e1, dP, rightDer_apply _ F, e2]
    change _ - Y j i x * rightDer (0, Pi.single j (e i)) P z = _
    rw [e3, e4]
    ring
  have h1 : fderiv ℝ P z ((1, 0), 0) = fderiv ℝ F x (1, 0) - L (1, 0) := dP 1 0
  have h2 := h.eq t u
  have h3 : L (1, fun j ↦ U j * ∑ i, Y j i x • e i) =
      L (1, 0) + ∑ j, ∑ i, Y j i x * L (x * dirAt e j i) := by
    rw [velocity_direction e Y x, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [h1, h2, hcoarse, h3]
  simp only [hfine, Finset.sum_add_distrib]
  change fieldDiv e F Y x + R x - L (1, 0) = _
  unfold fieldDiv
  ring

/-- **A BLOCK STEP CARRIES A CHANGE OF THE FINE POTENTIAL TO A CHANGE OF THE COARSE POTENTIAL.** If
    the derivative of the fine potential in a parameter is the divergence of a field against it
    plus a remainder, then the derivative of the potential after the block step, whose block
    averages may move with the parameter too, is the divergence of the carried field against it
    plus the mean of the remainder with the coarse field held. The equation is exact, at every
    sharpness of the kernel and at every coarse field of the group. -/
theorem carriesChange_step (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b : ℝ × (J → M) → K → M} (hb : FrameAverage Q b) {F : ℝ × (J → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) {Y : J → Fin 3 → ℝ × (J → M) → ℝ} {R : ℝ × (J → M) → ℝ}
    (h : CarriesChange e ρ F Y R) :
    CarriesChange e ρ (avgStepFree φ ρ b F) (carriedFlux φ e ρ b F Y) (carriedRest φ ρ b F R) := by
  have hι : Continuous fun (U : J → G) j ↦ ρ (U j) :=
    continuous_pi fun j ↦ hρ.cont.comp (continuous_apply j)
  have cP := contDiff_avgStepPot (φ := φ) hρ.cont hb.smooth hF
  have cQ := contDiff_carriedIntegrand (φ := φ) (e := e) hρ.cont hb.smooth h.smooth
  have cR : ContDiff ℝ ∞ fun z : (ℝ × (K → M)) × (J → M) ↦ R (z.1.1, z.2) :=
    h.rest.comp (fineCLM (M := M) (J := J) (K := K)).contDiff
  have cY : ∀ j i, ContDiff ℝ ∞ fun z : (ℝ × (K → M)) × (J → M) ↦ Y j i (z.1.1, z.2) :=
    fun j i ↦ (h.smooth j i).comp (fineCLM (M := M) (J := J) (K := K)).contDiff
  refine ⟨fun ℓ i ↦ contDiff_paramMean hι cP (cQ ℓ i), contDiff_paramMean hι cP cR,
    fun t g ↦ ?_⟩
  set v : ℝ × (K → M) := (t, fun ℓ ↦ ρ (g ℓ)) with hv
  -- the mean of each piece
  have m2 : ∀ ℓ i, paramMean (Measure.pi fun _ : J ↦ probHaar G) (fun (U : J → G) j ↦ ρ (U j))
      (avgStepPot φ ρ b F) (coarseDiv φ e ρ b F Y ℓ i) v =
      rightDer (dirAt e ℓ i) (carriedFlux φ e ρ b F Y ℓ i) v -
        carriedFlux φ e ρ b F Y ℓ i v * rightDer (dirAt e ℓ i) (avgStepFree φ ρ b F) v :=
    fun ℓ i ↦ by
      have h0 : LawInvariant (Measure.pi fun _ : J ↦ probHaar G)
          (fun (U : J → G) j ↦ ρ (U j)) (rightField (0 : J → M)) :=
        lawInvariant_congr (fun U ↦ (mul_zero _).symm) (lawInvariant_zero _ _)
      have h1 := linDer_paramMean_sub hι h0 (rightField (dirAt e ℓ i)) cP (cQ ℓ i) v
      simp only [rightField_prod] at h1
      exact h1.symm
  have m3 : ∀ j i, paramMean (Measure.pi fun _ : J ↦ probHaar G) (fun (U : J → G) j ↦ ρ (U j))
      (avgStepPot φ ρ b F) (fineDiv φ e ρ b F Y j i) v = 0 := fun j i ↦ by
    have h1 := linDer_paramMean_sub hι (lawInvariant_link hρ j i)
      (rightField (0 : ℝ × (K → M))) cP (cY j i) v
    simp only [rightField_prod] at h1
    have h0 : ∀ H : ℝ × (K → M) → ℝ, linDer (rightField (0 : ℝ × (K → M))) H v = 0 := fun H ↦ by
      change fderiv ℝ H v (v * 0) = 0
      rw [mul_zero, map_zero]
    rw [h0, h0, mul_zero, sub_zero] at h1
    exact h1.symm
  have c2 : ∀ ℓ i, Continuous (coarseDiv φ e ρ b F Y ℓ i) := fun ℓ i ↦
    (contDiff_rightDer (cQ ℓ i) _).continuous.sub
      ((cQ ℓ i).continuous.mul (contDiff_rightDer cP _).continuous)
  have c3 : ∀ j i, Continuous (fineDiv φ e ρ b F Y j i) := fun j i ↦
    (contDiff_rightDer (cY j i) _).continuous.sub
      ((cY j i).continuous.mul (contDiff_rightDer cP _).continuous)
  have c4 : Continuous fun z ↦ ∑ ℓ, ∑ i, coarseDiv φ e ρ b F Y ℓ i z :=
    continuous_finsetSum _ fun ℓ _ ↦ continuous_finsetSum _ fun i _ ↦ c2 ℓ i
  have c5 : Continuous fun z ↦ ∑ j, ∑ i, fineDiv φ e ρ b F Y j i z :=
    continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦ c3 j i
  have c6 : Continuous fun z : (ℝ × (K → M)) × (J → M) ↦
      R (z.1.1, z.2) + ∑ j, ∑ i, fineDiv φ e ρ b F Y j i z := cR.continuous.add c5
  have s2 : paramMean (Measure.pi fun _ : J ↦ probHaar G) (fun (U : J → G) j ↦ ρ (U j))
      (avgStepPot φ ρ b F) (fun z ↦ ∑ ℓ, ∑ i, coarseDiv φ e ρ b F Y ℓ i z) v =
        fieldDiv e (avgStepFree φ ρ b F) (carriedFlux φ e ρ b F Y) v := by
    refine (paramMean_sum hι _ cP.continuous
      (fun ℓ ↦ continuous_finsetSum _ fun i _ ↦ c2 ℓ i) v).trans ?_
    exact Finset.sum_congr rfl fun ℓ _ ↦ (paramMean_sum hι _ cP.continuous (c2 ℓ) v).trans
      (Finset.sum_congr rfl fun i _ ↦ m2 ℓ i)
  have s3 : paramMean (Measure.pi fun _ : J ↦ probHaar G) (fun (U : J → G) j ↦ ρ (U j))
      (avgStepPot φ ρ b F) (fun z ↦ ∑ j, ∑ i, fineDiv φ e ρ b F Y j i z) v = 0 := by
    refine (paramMean_sum hι _ cP.continuous
      (fun j ↦ continuous_finsetSum _ fun i _ ↦ c3 j i) v).trans ?_
    exact Finset.sum_eq_zero fun j _ ↦ (paramMean_sum hι _ cP.continuous (c3 j) v).trans
      (Finset.sum_eq_zero fun i _ ↦ m3 j i)
  refine (fderiv_paramFree hι cP v (1, 0)).trans ?_
  refine (paramMean_congr (R := fun z ↦ (∑ ℓ, ∑ i, coarseDiv φ e ρ b F Y ℓ i z) +
    (R (z.1.1, z.2) + ∑ j, ∑ i, fineDiv φ e ρ b F Y j i z)) fun u ↦
      pointwise_equation hq hρ hb hF h t g u).trans ?_
  rw [paramMean_add hι cP.continuous c4 c6, paramMean_add hι cP.continuous cR.continuous c5, s2, s3,
    add_zero]
  rfl

end Carry

/-! ## Section 9. The change between two values of the parameter -/

section Integral

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] {J : Type} [Fintype J] [DecidableEq J]
  {e : Fin 3 → M} {G : Type*} [Group G] {ρ : G →* M}

/-- The divergence is a smooth function. -/
theorem contDiff_fieldDiv {F : ℝ × (J → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {Y : J → Fin 3 → ℝ × (J → M) → ℝ} (hY : ∀ j i, ContDiff ℝ ∞ (Y j i)) :
    ContDiff ℝ ∞ (fieldDiv e F Y) :=
  ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦
    (contDiff_rightDer (hY j i) _).sub ((hY j i).mul (contDiff_rightDer hF _))

/-- **The difference of a potential at two values of the parameter is the integral of the divergence
    of the field and of the remainder.** -/
theorem CarriesChange.sub_eq_integral {F : ℝ × (J → M) → ℝ} {Y : J → Fin 3 → ℝ × (J → M) → ℝ}
    {R : ℝ × (J → M) → ℝ} (h : CarriesChange e ρ F Y R) (hF : ContDiff ℝ ∞ F) (U : J → G)
    (t₀ t₁ : ℝ) : F (t₁, fun j ↦ ρ (U j)) - F (t₀, fun j ↦ ρ (U j)) =
      ∫ t in t₀..t₁, (fieldDiv e F Y (t, fun j ↦ ρ (U j)) + R (t, fun j ↦ ρ (U j))) := by
  have hd : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun r : ℝ ↦ F (r, fun j ↦ ρ (U j)))
      (fieldDiv e F Y (t, fun j ↦ ρ (U j)) + R (t, fun j ↦ ρ (U j))) t := fun t _ ↦ by
    rw [← h.eq t U]
    exact (hasFDerivAt_of_smooth hF (t, fun j ↦ ρ (U j))).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t fun j ↦ ρ (U j)))
  have hc : Continuous fun t : ℝ ↦
      fieldDiv e F Y (t, fun j ↦ ρ (U j)) + R (t, fun j ↦ ρ (U j)) :=
    ((contDiff_fieldDiv hF h.smooth).add h.rest).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)).symm

/-- The divergence of the zero field. -/
theorem fieldDiv_zero (F : ℝ × (J → M) → ℝ) (x : ℝ × (J → M)) :
    fieldDiv e F (fun _ _ _ ↦ 0) x = 0 := by
  unfold fieldDiv
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [zero_mul, sub_zero]
  exact linDer_zero_fun _ _

/-- A potential that does not depend on the parameter carries no change. -/
theorem carriesChange_const {F : (J → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    CarriesChange e ρ (fun x : ℝ × (J → M) ↦ F x.2) (fun _ _ _ ↦ 0) fun _ ↦ 0 := by
  refine ⟨fun _ _ ↦ contDiff_const, contDiff_const, fun t U ↦ ?_⟩
  have h1 : fderiv ℝ (fun x : ℝ × (J → M) ↦ F x.2) (t, fun j ↦ ρ (U j)) (1, 0) = 0 := by
    have h2 := hasDerivAt_along (f := fun x : ℝ × (J → M) ↦ F x.2) (hF.comp contDiff_snd)
      (t, fun j ↦ ρ (U j)) (1, 0)
    have h3 : (fun r : ℝ ↦ F (((t, fun j ↦ ρ (U j)) : ℝ × (J → M)) + r • (1, 0)).2) =
        fun _ ↦ F fun j ↦ ρ (U j) := funext fun r ↦ by
      change F ((fun j ↦ ρ (U j)) + r • 0) = _
      rw [smul_zero, add_zero]
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const 0 _)
  rw [h1, fieldDiv_zero, add_zero]

end Integral

/-! ## Section 10. Every level of a ladder of block steps -/

section Ladder

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A smooth block average** that takes the fields with values in the frame to such fields. -/
structure FrameMap {J K : Type} [Fintype J] [Fintype K] (Q : Submodule ℝ M)
    (b : (J → M) → K → M) : Prop where
  smooth : ContDiff ℝ ∞ b
  mem : ∀ U : J → M, (∀ j, U j ∈ Q) → ∀ ℓ, b U ℓ ∈ Q

/-- **The potential after one block step** with the block average `b`. -/
def stepPot {J K : Type} [Fintype J] [Fintype K] (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (b : (J → M) → K → M) (F : (J → M) → ℝ) : (K → M) → ℝ :=
  paramFree (Measure.pi fun _ : J ↦ probHaar G) (fun U j ↦ ρ (U j))
    fun z : (K → M) × (J → M) ↦ F z.2 - ∑ ℓ, linkLog φ ρ (b z.2 ℓ, z.1 ℓ)

/-- At one value of the parameter the step with moving averages is the step with the averages at
    that value. -/
theorem avgStepFree_eq_stepPot {J K : Type} [Fintype J] [Fintype K] (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (b : ℝ × (J → M) → K → M) (F : ℝ × (J → M) → ℝ) (t : ℝ) (V : K → M) :
    avgStepFree φ ρ b F (t, V) = stepPot φ ρ (fun U ↦ b (t, U)) (fun U ↦ F (t, U)) V := rfl

variable {J : ℕ → Type} [∀ n, Fintype (J n)]

/-- **The potential of every level of a ladder** with the block averages `b n`. -/
def levelPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ n, (J n → M) → J (n + 1) → M)
    (F₀ : (J 0 → M) → ℝ) : ∀ n, (J n → M) → ℝ
  | 0 => F₀
  | n + 1 => stepPot φ ρ (b n) (levelPot φ ρ b F₀ n)

/-- The potential of every level when the averages and the first potential move with a
    parameter. -/
def ladderPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ n, ℝ × (J n → M) → J (n + 1) → M)
    (F₀ : ℝ × (J 0 → M) → ℝ) : ∀ n, ℝ × (J n → M) → ℝ
  | 0 => F₀
  | n + 1 => avgStepFree φ ρ (b n) (ladderPot φ ρ b F₀ n)

/-- **The field at every level.** -/
def ladderFlux [∀ n, DecidableEq (J n)] (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M)
    (b : ∀ n, ℝ × (J n → M) → J (n + 1) → M) (F₀ : ℝ × (J 0 → M) → ℝ)
    (Y₀ : J 0 → Fin 3 → ℝ × (J 0 → M) → ℝ) : ∀ n, J n → Fin 3 → ℝ × (J n → M) → ℝ
  | 0 => Y₀
  | n + 1 => carriedFlux φ e ρ (b n) (ladderPot φ ρ b F₀ n) (ladderFlux φ e ρ b F₀ Y₀ n)

/-- **The remainder at every level**: its mean with the field of the level held. -/
def ladderRest (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ n, ℝ × (J n → M) → J (n + 1) → M)
    (F₀ R₀ : ℝ × (J 0 → M) → ℝ) : ∀ n, ℝ × (J n → M) → ℝ
  | 0 => R₀
  | n + 1 => carriedRest φ ρ (b n) (ladderPot φ ρ b F₀ n) (ladderRest φ ρ b F₀ R₀ n)

/-- At one value of the parameter the levels are those of the ladder with the averages and the first
    potential at that value. -/
theorem ladderPot_eq_levelPot (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (b : ∀ n, ℝ × (J n → M) → J (n + 1) → M) (F₀ : ℝ × (J 0 → M) → ℝ) (t : ℝ) :
    ∀ (n : ℕ) (V : J n → M), ladderPot φ ρ b F₀ n (t, V) =
      levelPot φ ρ (fun n U ↦ b n (t, U)) (fun U ↦ F₀ (t, U)) n V
  | 0, _ => rfl
  | n + 1, V => by
    change stepPot φ ρ (fun U ↦ b n (t, U)) (fun U ↦ ladderPot φ ρ b F₀ n (t, U)) V =
      stepPot φ ρ (fun U ↦ b n (t, U))
        (levelPot φ ρ (fun n U ↦ b n (t, U)) (fun U ↦ F₀ (t, U)) n) V
    rw [show (fun U ↦ ladderPot φ ρ b F₀ n (t, U)) =
      levelPot φ ρ (fun n U ↦ b n (t, U)) (fun U ↦ F₀ (t, U)) n from
        funext fun U ↦ ladderPot_eq_levelPot φ ρ b F₀ t n U]

/-- A remainder zero at the first level is zero at every level. -/
theorem ladderRest_zero (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ n, ℝ × (J n → M) → J (n + 1) → M)
    (F₀ : ℝ × (J 0 → M) → ℝ) (n : ℕ) (x : ℝ × (J n → M)) :
    ladderRest φ ρ b F₀ (fun _ ↦ 0) n x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change paramMean (Measure.pi fun _ : J n ↦ probHaar G) (fun U j ↦ ρ (U j))
      (avgStepPot φ ρ (b n) (ladderPot φ ρ b F₀ n))
      (fun z ↦ ladderRest φ ρ b F₀ (fun _ ↦ 0) n (z.1.1, z.2)) x = 0
    unfold paramMean potMean
    simp only [ih, mul_zero, integral_zero, zero_div]

variable [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G]
  [∀ n, DecidableEq (J n)] {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

/-- **EVERY LEVEL OF A LADDER OF BLOCK STEPS CARRIES THE CHANGE**: with block averages that move
    with a parameter at every level and a first potential whose change is a divergence plus a
    remainder, the potential of every level is smooth and its change is the divergence of the field
    of the level against it plus the mean of the remainder with the field of the level held. -/
theorem ladder_carriesChange (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b : ∀ n, ℝ × (J n → M) → J (n + 1) → M} (hb : ∀ n, FrameAverage Q (b n))
    {F₀ : ℝ × (J 0 → M) → ℝ} (hF : ContDiff ℝ ∞ F₀) {Y₀ : J 0 → Fin 3 → ℝ × (J 0 → M) → ℝ}
    {R₀ : ℝ × (J 0 → M) → ℝ} (h : CarriesChange e ρ F₀ Y₀ R₀) :
    ∀ n, ContDiff ℝ ∞ (ladderPot φ ρ b F₀ n) ∧
      CarriesChange e ρ (ladderPot φ ρ b F₀ n) (ladderFlux φ e ρ b F₀ Y₀ n)
        (ladderRest φ ρ b F₀ R₀ n)
  | 0 => ⟨hF, h⟩
  | n + 1 => by
    have ih := ladder_carriesChange hq hρ hb hF h n
    exact ⟨contDiff_avgStepFree hρ.cont (hb n).smooth ih.1,
      carriesChange_step hq hρ (hb n) ih.1 ih.2⟩

/-- **TWO LADDERS WITH THE SAME FIRST POTENTIAL AND BLOCK AVERAGES AT TWO VALUES OF A PARAMETER**:
    the potentials of every level differ, at every field of the group, by the integral over the
    parameter of the divergence of one explicit field against the potential. -/
theorem levelPot_sub_eq_integral (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b : ∀ n, ℝ × (J n → M) → J (n + 1) → M} (hb : ∀ n, FrameAverage Q (b n))
    {F₀ : (J 0 → M) → ℝ} (hF : ContDiff ℝ ∞ F₀) (t₀ t₁ : ℝ) (n : ℕ) (U : J n → G) :
    levelPot φ ρ (fun n U ↦ b n (t₁, U)) F₀ n (fun j ↦ ρ (U j)) -
      levelPot φ ρ (fun n U ↦ b n (t₀, U)) F₀ n (fun j ↦ ρ (U j)) =
      ∫ t in t₀..t₁, fieldDiv e (ladderPot φ ρ b (fun x ↦ F₀ x.2) n)
        (ladderFlux φ e ρ b (fun x ↦ F₀ x.2) (fun _ _ _ ↦ 0) n) (t, fun j ↦ ρ (U j)) := by
  obtain ⟨h1, h2⟩ := ladder_carriesChange hq hρ hb
    (F₀ := fun x : ℝ × (J 0 → M) ↦ F₀ x.2) (hF.comp contDiff_snd) (carriesChange_const hF) n
  have h3 := h2.sub_eq_integral h1 U t₀ t₁
  simp only [ladderRest_zero, add_zero] at h3
  rw [ladderPot_eq_levelPot, ladderPot_eq_levelPot] at h3
  exact h3

/-- The averages between two block averages. -/
def betweenAverages {I K : Type} (b₀ b₁ : (I → M) → K → M) (x : ℝ × (I → M)) : K → M :=
  (1 - x.1) • b₀ x.2 + x.1 • b₁ x.2

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem frameAverage_between {I K : Type} [Fintype I] [Fintype K] {b₀ b₁ : (I → M) → K → M}
    (h₀ : FrameMap Q b₀) (h₁ : FrameMap Q b₁) : FrameAverage Q (betweenAverages b₀ b₁) where
  smooth := ((contDiff_const.sub contDiff_fst).smul (h₀.smooth.comp contDiff_snd)).add
    (contDiff_fst.smul (h₁.smooth.comp contDiff_snd))
  mem _ U hU ℓ := Q.add_mem (Q.smul_mem _ (h₀.mem U hU ℓ)) (Q.smul_mem _ (h₁.mem U hU ℓ))

/-- **ANY TWO LADDERS OF BLOCK STEPS WITH THE SAME FIRST POTENTIAL** differ at every level by the
    integral of the divergence of one field: the levels of the two ladders are carried into one
    another by a change of the variables. -/
theorem two_ladders (hq : QuatFrame φ e Q) {ρ : G →* M} (hρ : QuatHom e Q ρ)
    {b₀ b₁ : ∀ n, (J n → M) → J (n + 1) → M} (h₀ : ∀ n, FrameMap Q (b₀ n))
    (h₁ : ∀ n, FrameMap Q (b₁ n)) {F₀ : (J 0 → M) → ℝ} (hF : ContDiff ℝ ∞ F₀) (n : ℕ)
    (U : J n → G) :
    levelPot φ ρ b₁ F₀ n (fun j ↦ ρ (U j)) - levelPot φ ρ b₀ F₀ n (fun j ↦ ρ (U j)) =
      ∫ t in (0 : ℝ)..1, fieldDiv e
        (ladderPot φ ρ (fun n ↦ betweenAverages (b₀ n) (b₁ n)) (fun x ↦ F₀ x.2) n)
        (ladderFlux φ e ρ (fun n ↦ betweenAverages (b₀ n) (b₁ n)) (fun x ↦ F₀ x.2)
          (fun _ _ _ ↦ 0) n) (t, fun j ↦ ρ (U j)) := by
  have h := levelPot_sub_eq_integral hq hρ
    (b := fun n ↦ betweenAverages (b₀ n) (b₁ n)) (fun n ↦ frameAverage_between (h₀ n) (h₁ n))
    hF 0 1 n U
  have e0 : (fun (n : ℕ) (U : J n → M) ↦ betweenAverages (b₀ n) (b₁ n) (0, U)) = b₀ := by
    funext n U
    change (1 - (0 : ℝ)) • b₀ n U + (0 : ℝ) • b₁ n U = b₀ n U
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have e1 : (fun (n : ℕ) (U : J n → M) ↦ betweenAverages (b₀ n) (b₁ n) (1, U)) = b₁ := by
    funext n U
    change (1 - (1 : ℝ)) • b₀ n U + (1 : ℝ) • b₁ n U = b₁ n U
    rw [sub_self, zero_smul, zero_add, one_smul]
  rw [e0, e1] at h
  exact h

end Ladder

/-! ## Section 11. The matrices of SU(2) are a quaternion frame -/

section Matrices

/-- The two by two complex matrices. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- **Three directions of the Lie algebra of SU(2)**, each with the square minus one. -/
def su2Dir : Fin 3 → Mat2 :=
  ![!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

/-- **The real multiples of the matrices of SU(2) and their sums**: the matrices with the rows
    `(p, q)` and `(-q̄, p̄)`. -/
def quatSpace : Submodule ℝ Mat2 where
  carrier := {b | b 1 1 = star (b 0 0) ∧ b 1 0 = -star (b 0 1)}
  add_mem' := fun {x y} hx hy ↦ by
    refine ⟨?_, ?_⟩
    · change x 1 1 + y 1 1 = star (x 0 0 + y 0 0)
      rw [hx.1, hy.1, star_add]
    · change x 1 0 + y 1 0 = -star (x 0 1 + y 0 1)
      rw [hx.2, hy.2, star_add, neg_add]
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · change (0 : ℂ) = star 0
      rw [star_zero]
    · change (0 : ℂ) = -star 0
      rw [star_zero, neg_zero]
  smul_mem' := fun c x hx ↦ by
    refine ⟨?_, ?_⟩
    · change c • x 1 1 = star (c • x 0 0)
      rw [hx.1, star_smul, star_trivial c]
    · change c • x 1 0 = -star (c • x 0 1)
      rw [hx.2, star_smul, star_trivial c, smul_neg]

theorem mem_quatSpace_iff {b : Mat2} :
    b ∈ quatSpace ↔ b 1 1 = star (b 0 0) ∧ b 1 0 = -star (b 0 1) := Iff.rfl

/-- The matrix with the rows `(p, q)` and `(-q̄, p̄)`. -/
theorem quat_form {b : Mat2} (h : b ∈ quatSpace) :
    ∃ p q : ℂ, b = !![p, q; -star q, star p] := by
  refine ⟨b 0 0, b 0 1, ?_⟩
  rw [← h.1, ← h.2]
  exact Matrix.eta_fin_two b

theorem quat_mul_mem {x y : Mat2} (hx : x ∈ quatSpace) (hy : y ∈ quatSpace) :
    x * y ∈ quatSpace := by
  obtain ⟨p, q, rfl⟩ := quat_form hx
  obtain ⟨r, s, rfl⟩ := quat_form hy
  rw [mem_quatSpace_iff]
  constructor <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_add, star_mul',
      star_neg, star_star]
    ring

theorem quat_star_mem {x : Mat2} (hx : x ∈ quatSpace) : star x ∈ quatSpace := by
  obtain ⟨p, q, rfl⟩ := quat_form hx
  rw [mem_quatSpace_iff, Matrix.star_eq_conjTranspose]
  simp [Matrix.conjTranspose_apply]

theorem su2Dir_sq (i : Fin 3) : su2Dir i * su2Dir i = -1 := by
  fin_cases i <;>
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [su2Dir, Matrix.mul_apply, Fin.sum_univ_two]

theorem su2Dir_mem (i : Fin 3) : su2Dir i ∈ quatSpace := by
  rw [mem_quatSpace_iff]
  fin_cases i <;> simp [su2Dir]

theorem su2Dir_skew (i : Fin 3) (t : ℝ) : (t • su2Dir i)ᴴ = -(t • su2Dir i) := by
  rw [Matrix.conjTranspose_smul, star_trivial, ← smul_neg]
  congr 1
  fin_cases i <;>
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [su2Dir]

/-- The product of two multiples of matrices of SU(2) in the coordinates of the unit and of the
    three directions. -/
theorem su2_parseval {b D : Mat2} (hb : b ∈ quatSpace) (hD : D ∈ quatSpace) :
    reTraceCLM 2 (star b) * reTraceCLM 2 (star D) +
      ∑ i, reTraceCLM 2 (star b * su2Dir i) * reTraceCLM 2 (star D * su2Dir i) =
      2 * reTraceCLM 2 (star b * D) := by
  obtain ⟨p, q, rfl⟩ := quat_form hb
  obtain ⟨r, s, rfl⟩ := quat_form hD
  simp only [reTraceCLM_apply, Matrix.trace_fin_two, Fin.sum_univ_three, su2Dir,
    Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  simp
  ring

/-- **The real multiples of the matrices of SU(2) are a quaternion frame** for the real part of the
    trace. -/
theorem quatFrame_su2 : QuatFrame (reTraceCLM 2) su2Dir quatSpace where
  sq := su2Dir_sq
  dir := su2Dir_mem
  mul := quat_mul_mem
  star := quat_star_mem
  parseval := su2_parseval

theorem quat_one_mem : (1 : Mat2) ∈ quatSpace := by
  rw [mem_quatSpace_iff]
  simp

/-- A multiple of a matrix of SU(2) that is unitary has the determinant one. -/
theorem det_eq_one_of_quat {x : Mat2} (hx : x ∈ quatSpace) (h : x * star x = 1) : x.det = 1 := by
  obtain ⟨p, q, rfl⟩ := quat_form hx
  have h1 := congrFun (congrFun h 0) 0
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq] at h1
  rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add]
  exact h1

/-- The exponential of a multiple of a direction is a multiple of a matrix of SU(2). -/
theorem exp_mem_quat {x : Mat2} (hx : x ∈ quatSpace) : NormedSpace.exp x ∈ quatSpace := by
  have h1 : ∀ n : ℕ, x ^ n ∈ quatSpace := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero]
      exact quat_one_mem
    | succ n ih =>
      rw [pow_succ]
      exact quat_mul_mem ih hx
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tendsto_sum_nat
  exact (Submodule.closed_of_finiteDimensional quatSpace).mem_of_tendsto h3
    (Filter.Eventually.of_forall fun n ↦ quatSpace.sum_mem fun k _ ↦ quatSpace.smul_mem _ (h1 k))

/-- The one-parameter subgroup of SU(2) along the direction `i`. -/
def su2Move (i : Fin 3) (t : ℝ) : SU2Group :=
  ⟨expUnitary (t • su2Dir i) (su2Dir_skew i t), det_eq_one_of_quat
    (exp_mem_quat (quatSpace.smul_mem t (su2Dir_mem i)))
    (Matrix.mem_unitaryGroup_iff.mp (expUnitary (t • su2Dir i) (su2Dir_skew i t)).2)⟩

/-- A matrix of SU(2) is in the frame. -/
theorem su2_mem_quat (g : SU2Group) : (g.1.1 : Mat2) ∈ quatSpace := by
  have h1 : (g.1.1 : Mat2) * star g.1.1 = 1 := Matrix.mem_unitaryGroup_iff.mp g.1.2
  have h2 : (g.1.1 : Mat2).det = 1 := g.2
  have h3 : star (g.1.1 : Mat2) = (g.1.1 : Mat2).adjugate := by
    have h4 : (g.1.1 : Mat2).adjugate * g.1.1 = 1 := by
      rw [Matrix.adjugate_mul, h2, one_smul]
    calc star (g.1.1 : Mat2) = (g.1.1 : Mat2).adjugate * g.1.1 * star g.1.1 := by rw [h4, one_mul]
      _ = (g.1.1 : Mat2).adjugate := by rw [mul_assoc, h1, mul_one]
  rw [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] at h3
  have e1 := congrFun (congrFun h3 0) 0
  have e2 := congrFun (congrFun h3 1) 0
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1 e2
  refine ⟨e1.symm, ?_⟩
  rw [e2, neg_neg]

/-- The carrier of SU(2) among the unitary matrices. -/
abbrev su2Lie : IsCompactConnectedSimpleLieGroup SU2Group := su2IsCompactConnectedSimpleLieGroup

/-- The homomorphism of the ladder of SU(2) into the matrices. -/
def su2Hom : carrierRange su2Lie →* Mat2 := matrixHom su2Lie

theorem su2Hom_eq (s : SU2Group) (h : carrierHom su2Lie s ∈ carrierRange su2Lie) :
    su2Hom ⟨carrierHom su2Lie s, h⟩ = s.1.1 := rfl

theorem exists_su2Hom_eq (g : carrierRange su2Lie) : ∃ s : SU2Group, su2Hom g = s.1.1 := by
  obtain ⟨u, s, rfl⟩ := g
  exact ⟨s, rfl⟩

theorem unitaryHom_su2 : UnitaryHom su2Hom := unitaryHom_matrixHom su2Lie

/-- The value of a unitary homomorphism times its star is one. -/
theorem mul_star_of_unitaryHom {G M : Type*} [Group G] [TopologicalSpace G] [NormedRing M]
    [StarRing M] {ρ : G →* M} (h : UnitaryHom ρ) (g : G) : ρ g * star (ρ g) = 1 := by
  rw [← h.inv, ← map_mul, mul_inv_cancel, map_one]

theorem su2Hom_quat (g : carrierRange su2Lie) : su2Hom g ∈ quatSpace := by
  obtain ⟨s, hs⟩ := exists_su2Hom_eq g
  rw [hs]
  exact su2_mem_quat s

theorem su2Hom_move (i : Fin 3) :
    ∃ gam : ℝ → carrierRange su2Lie, ∀ t, su2Hom (gam t) = NormedSpace.exp (t • su2Dir i) :=
  ⟨fun t ↦ ⟨carrierHom su2Lie (su2Move i t), ⟨su2Move i t, rfl⟩⟩,
    fun t ↦ su2Hom_eq (su2Move i t) _⟩

/-- **The carrier of SU(2) in the matrices is a homomorphism into the units of the frame** that
    holds the one-parameter subgroups of the three directions: the homomorphism of the ladder of
    SU(2). -/
theorem quatHom_su2 : QuatHom su2Dir quatSpace su2Hom :=
  ⟨unitaryHom_su2.cont, mul_star_of_unitaryHom unitaryHom_su2, su2Hom_quat, su2Hom_move⟩

end Matrices

/-! ## Section 12. The stapled block step -/

section Stapled

variable {Nc Nf : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

/-- **The stapled block average** times the sharpness `a`: `a / 192` times the sum of the values of
    the 192 stapled paths of the coarse link. -/
def stapledMean (a : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) : M :=
  (a / 192) • ∑ t ∈ pathTerms ℓ.2, fieldWordVal U (pathWord (fun f ↦ f) ℓ t)

omit [NormedAlgebra ℝ M] in
/-- The value of a path word read through a map of the links. -/
theorem fieldWordVal_pathWord_comp {I : Type*} (f : I → M) (j : Link4D Nf → I) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : fieldWordVal f (pathWord j ℓ t) =
      fieldWordVal (fun k ↦ f (j k)) (pathWord (fun k ↦ k) ℓ t) := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), fieldWordVal f (stepWord (M := M) j y ν b) =
      fieldWordVal (fun k ↦ f (j k)) (stepWord (M := M) (fun k ↦ k) y ν b) := fun y ν b ↦ by
    cases b <;> rfl
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fieldWordVal f (fwdWord (M := M) j z η σ) =
        fieldWordVal (fun k ↦ f (j k)) (fwdWord (M := M) (fun k ↦ k) z η σ) := fun z η σ ↦ by
    unfold fwdWord
    simp only [fieldWordVal_append, h1]
  unfold pathWord
  simp only [fieldWordVal_append, fieldWordVal_starWord, h2]
  rfl

/-- **The exponent of the kernel at a coarse link is the pairing of the stapled average with the
    variable of the link.** -/
theorem linkExponent_eq_lpair [StarModule ℝ M] {I : Type*} (a : ℝ) (φ : M →L[ℝ] ℝ)
    (j : Link4D Nf → I) (i : I) (ℓ : Link4D Nc) (f : I → M) :
    linkExponent a φ j i ℓ f = lpair φ (stapledMean a (fun k ↦ f (j k)) ℓ) (f i) := by
  unfold linkExponent wordsFun wordFun lpair stapledMean
  rw [star_smul, star_trivial, star_sum, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [fieldWordVal_append, fieldWordVal_starWord, fieldWordVal_pathWord_comp]
  change a / 192 * φ (_ * (f i * 1)) = _
  rw [mul_one]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The joint potential of the stapled block step** is the fine potential less the logarithms of
    the densities of the coarse links at their stapled averages. -/
theorem jointPotential_eq [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ) (V : Link4D Nc → M)
    (U : Link4D Nf → M) : jointPotential a φ ρ F (V, U) =
      F U - ∑ ℓ, linkLog φ ρ (stapledMean a U ℓ, V ℓ) := by
  have h1 : ∀ ℓ : Link4D Nc,
      linkFree a φ ρ ℓ U = -Real.log (linkMass φ ρ (stapledMean a U ℓ)) := fun ℓ ↦ by
    change -Real.log (∫ v, Real.exp (-(-linkExponent a φ Sum.inl (Sum.inr ()) ℓ
      (endCLM (U, ρ v)))) ∂(probHaar G)) = _
    simp only [neg_neg, linkExponent_eq_lpair]
    rfl
  unfold jointPotential linkLog
  simp only [h1, linkExponent_eq_lpair, sub_eq_add_neg]
  rfl

/-- **THE FREE ENERGY OF THE STAPLED BLOCK STEP IS THE POTENTIAL AFTER THE STEP WITH THE STAPLED
    AVERAGE.** -/
theorem stepFree_eq_stepPot [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ) :
    stepFree (Nc := Nc) ∅ a φ ρ F = stepPot φ ρ (stapledMean a) F := by
  funext V
  change potFree _ (fun U : Link4D Nf → G ↦ jointPotential a φ ρ F (V, unitOn ∅ ρ U)) =
    potFree _ fun U : Link4D Nf → G ↦ F (fun k ↦ ρ (U k)) -
      ∑ ℓ, linkLog φ ρ (stapledMean a (fun k ↦ ρ (U k)) ℓ, V ℓ)
  congr 1
  funext U
  rw [unitOn_empty, jointPotential_eq]

/-- **The stapled average is a smooth block average of the frame.** -/
theorem frameMap_stapledMean [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M]
    [StarModule ℝ M] {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}
    (hq : QuatFrame φ e Q) (a : ℝ) :
    FrameMap (J := Link4D Nf) (K := Link4D Nc) Q (stapledMean a) where
  smooth := by
    refine contDiff_pi.mpr fun ℓ ↦ ?_
    have h : ContDiff ℝ ∞ fun U : Link4D Nf → M ↦
        ∑ t ∈ pathTerms ℓ.2, fieldWordVal U (pathWord (fun f ↦ f) ℓ t) :=
      ContDiff.sum fun t _ ↦ contDiff_fieldWordVal _
    exact h.const_smul (a / 192)
  mem U hU ℓ := by
    have h0 : (1 : M) ∈ Q := by
      have h := Q.neg_mem (hq.mul (hq.dir 0) (hq.dir 0))
      rwa [hq.sq, neg_neg] at h
    have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        fieldWordVal U (stepWord (M := M) (fun k ↦ k) y ν b) ∈ Q := fun y ν b ↦ by
      cases b with
      | false => exact h0
      | true => exact hq.mul (hU _) h0
    have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        fieldWordVal U (fwdWord (M := M) (fun k ↦ k) z η σ) ∈ Q := fun z η σ ↦ by
      unfold fwdWord
      simp only [fieldWordVal_append]
      exact hq.mul (hq.mul (hq.mul (h1 _ _ _) (h1 _ _ _)) (h1 _ _ _)) (h1 _ _ _)
    refine Q.smul_mem _ (Q.sum_mem fun t _ ↦ ?_)
    unfold pathWord
    rw [fieldWordVal_append, fieldWordVal_append, fieldWordVal_starWord]
    exact hq.mul (hq.mul (h2 _ _ _) (hq.mul (hU _) (hq.mul (hU _) h0))) (hq.star (h2 _ _ _))

/-- **The stapled averages with a sharpness that moves** are a smooth family of block averages of
    the frame. -/
theorem frameAverage_stapledMean [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M]
    [StarModule ℝ M] {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}
    (hq : QuatFrame φ e Q) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    FrameAverage (J := Link4D Nf) (K := Link4D Nc) Q fun x ↦ stapledMean (a x.1) x.2 where
  smooth := by
    refine contDiff_pi.mpr fun ℓ ↦ ?_
    have h : ContDiff ℝ ∞ fun U : Link4D Nf → M ↦
        ∑ t ∈ pathTerms ℓ.2, fieldWordVal U (pathWord (fun f ↦ f) ℓ t) :=
      ContDiff.sum fun t _ ↦ contDiff_fieldWordVal _
    exact ((ha.comp contDiff_fst).div_const 192).smul (h.comp contDiff_snd)
  mem t U hU ℓ := (frameMap_stapledMean hq (a t)).mem U hU ℓ

end Stapled

/-! ## Section 13. The levels of the ladder and the coupling -/

section Tower

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}
  {ρ : G →* M}

omit [NormedStarGroup M] [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- At the fields of the group the weight of the joint potential with the stapled averages is the
    stapled kernel times the fine weight. -/
theorem exp_neg_avgStepPot {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hu : UnitaryHom ρ) (a : ℝ → ℝ) (F : ℝ × (Link4D Nf → M) → ℝ) (β : ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → G) :
    Real.exp (-avgStepPot φ ρ (fun x ↦ stapledMean (a x.1) x.2) F
      ((β, fun ℓ ↦ ρ (V ℓ)), fun j ↦ ρ (U j))) =
      stapledBlockKer G (fun g ↦ φ (ρ g)) (a β) U V * Real.exp (-F (β, fun j ↦ ρ (U j))) := by
  have h := exp_neg_jointPotential hu (a β) φ (fun U ↦ F (β, U)) V U
  rw [jointPotential_eq] at h
  exact h

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Wilson's potential is linear in the coupling. -/
theorem wilsonFieldPotential_linear {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (U : Link4D N → M) : wilsonFieldPotential β φ U = β * wilsonFieldPotential 1 φ U := by
  unfold wilsonFieldPotential wordsFun
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- **THE LOGARITHM OF THE WEIGHT OF EVERY LEVEL OF THE LADDER CHANGES WITH THE COUPLING BY THE MEAN
    OF WILSON'S ACTION WITH THE FIELD OF THE LEVEL HELD, LESS THE DIVERGENCE OF A FIELD**: for the
    ladder of depth `r` over the box `Nc` with sharpnesses that are smooth functions of the
    coupling, the weight of the level `k` is the exponential of minus a smooth potential `F`, whose
    derivative in the coupling is the divergence of a smooth field `Y` against `F` less the block of
    the action at the level `k` (`towerBlock`). The change of the sharpnesses enters the field `Y`
    alone. -/
theorem exists_level_change (hq : QuatFrame φ e Q) (hu : UnitaryHom ρ) (hρ : QuatHom e Q ρ)
    {aSeq : ℕ → ℝ → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (aSeq k)) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) : ∀ n k : ℕ, k + n = r →
    ∃ (F : ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ)
      (Y : Link4D (scaleBox4D k Nc) → Fin 3 → ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ)
      (R : ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ),
      ContDiff ℝ ∞ F ∧ CarriesChange e ρ F Y R ∧
      (∀ (β : ℝ) (V : Link4D (scaleBox4D k Nc) → G),
        towerLevelWeight G (fun g ↦ φ (ρ g)) (fun k ↦ aSeq k β) β Nc r k V =
          Real.exp (-F (β, fun ℓ ↦ ρ (V ℓ)))) ∧
      ∀ (β : ℝ) (V : Link4D (scaleBox4D k Nc) → G), R (β, fun ℓ ↦ ρ (V ℓ)) =
        -towerBlock (fun g ↦ φ (ρ g)) (fun k ↦ aSeq k β) β Nc r
          (wilsonAction4D (fun g ↦ φ (ρ g)) 1) k V := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = r := by omega
    have c1 : ContDiff ℝ ∞ fun x : ℝ × (Link4D (scaleBox4D k Nc) → M) ↦
        wilsonFieldPotential 1 φ x.2 := (contDiff_wilsonFieldPotential 1 φ).comp contDiff_snd
    have c2 : ContDiff ℝ ∞ fun x : ℝ × (Link4D (scaleBox4D k Nc) → M) ↦
        x.1 * wilsonFieldPotential 1 φ x.2 := contDiff_fst.mul c1
    refine ⟨fun x ↦ x.1 * wilsonFieldPotential 1 φ x.2, fun _ _ _ ↦ 0,
      fun x ↦ wilsonFieldPotential 1 φ x.2, c2, ⟨fun _ _ ↦ contDiff_const, c1, fun t U ↦ ?_⟩,
      fun β V ↦ ?_, fun β V ↦ ?_⟩
    · have h1 := hasDerivAt_along (f := fun x : ℝ × (Link4D (scaleBox4D k Nc) → M) ↦
        x.1 * wilsonFieldPotential 1 φ x.2) c2 (t, fun j ↦ ρ (U j)) (1, 0)
      have h2 : (fun r : ℝ ↦ (((t, fun j ↦ ρ (U j)) : ℝ × (Link4D (scaleBox4D k Nc) → M)) +
          r • (1, 0)).1 * wilsonFieldPotential 1 φ
            (((t, fun j ↦ ρ (U j)) : ℝ × (Link4D (scaleBox4D k Nc) → M)) + r • (1, 0)).2) =
          fun r ↦ (t + r) * wilsonFieldPotential 1 φ fun j ↦ ρ (U j) := funext fun r ↦ by
        change (t + r • (1 : ℝ)) * wilsonFieldPotential 1 φ ((fun j ↦ ρ (U j)) + r • 0) = _
        rw [smul_zero, add_zero, smul_eq_mul, mul_one]
      rw [h2] at h1
      have h3 : HasDerivAt (fun r : ℝ ↦ (t + r) * wilsonFieldPotential 1 φ fun j ↦ ρ (U j))
          (1 * wilsonFieldPotential 1 φ fun j ↦ ρ (U j)) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add t).mul_const _
      rw [h1.unique h3, one_mul, fieldDiv_zero, zero_add]
    · have h1 := wilsonFieldPotential_group β φ ρ hu.inv V
      rw [towerLevelWeight_top]
      change Real.exp _ = Real.exp (-(β * wilsonFieldPotential 1 φ fun ℓ ↦ ρ (V ℓ)))
      rw [← wilsonFieldPotential_linear, h1, neg_neg]
    · rw [towerBlock_top]
      exact wilsonFieldPotential_group 1 φ ρ hu.inv V
  | succ n ih =>
    intro k hk
    have hlt : k < r := by omega
    obtain ⟨F, Y, R, hF, hC, hW, hR⟩ := ih (k + 1) (by omega)
    have hb : FrameAverage (J := Link4D (scaleBox4D (k + 1) Nc)) (K := Link4D (scaleBox4D k Nc)) Q
        fun x ↦ stapledMean (aSeq k x.1) x.2 := frameAverage_stapledMean hq (ha k)
    have hFβ : ∀ β : ℝ, ContDiff ℝ ∞ fun U : Link4D (scaleBox4D (k + 1) Nc) → M ↦ F (β, U) :=
      fun β ↦ hF.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨avgStepFree φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F,
      carriedFlux φ e ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F Y,
      carriedRest φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F R,
      contDiff_avgStepFree hρ.cont hb.smooth hF, carriesChange_step hq hρ hb hF hC,
      fun β V ↦ ?_, fun β V ↦ ?_⟩
    · have e0 : avgStepFree φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F (β, fun ℓ ↦ ρ (V ℓ)) =
          stepFree ∅ (aSeq k β) φ ρ (fun U ↦ F (β, U)) fun ℓ ↦ ρ (V ℓ) := by
        rw [stepFree_eq_stepPot]
        rfl
      rw [towerLevelWeight_step _ _ _ _ _ hlt, e0]
      exact stepStapledWeight_eq_exp_neg_stepFree hu (aSeq k β) φ (hFβ β) (hW β) V
    · have e1 : ∀ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          Real.exp (-avgStepPot φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F
            ((β, fun ℓ ↦ ρ (V ℓ)), fun j ↦ ρ (U j))) =
          stapledBlockKer G (fun g ↦ φ (ρ g)) (aSeq k β) U V *
            towerLevelWeight G (fun g ↦ φ (ρ g)) (fun k ↦ aSeq k β) β Nc r (k + 1) U :=
        fun U ↦ by rw [exp_neg_avgStepPot hu, hW]
      have e2 : ∀ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          Real.exp (-avgStepPot φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F
            ((β, fun ℓ ↦ ρ (V ℓ)), fun j ↦ ρ (U j))) * R (β, fun j ↦ ρ (U j)) =
          -(stapledBlockKer G (fun g ↦ φ (ρ g)) (aSeq k β) U V *
            (towerLevelWeight G (fun g ↦ φ (ρ g)) (fun k ↦ aSeq k β) β Nc r (k + 1) U *
              towerBlock (fun g ↦ φ (ρ g)) (fun k ↦ aSeq k β) β Nc r
                (wilsonAction4D (fun g ↦ φ (ρ g)) 1) (k + 1) U)) := fun U ↦ by
        rw [e1, hR]
        ring
      rw [towerBlock_step _ _ _ _ hlt]
      unfold levelStep weightCondFluctExpect stepStapledWeight
      change (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          Real.exp (-avgStepPot φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F
            ((β, fun ℓ ↦ ρ (V ℓ)), fun j ↦ ρ (U j))) * R (β, fun j ↦ ρ (U j))
            ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) /
        (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          Real.exp (-avgStepPot φ ρ (fun x ↦ stapledMean (aSeq k x.1) x.2) F
            ((β, fun ℓ ↦ ρ (V ℓ)), fun j ↦ ρ (U j)))
            ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) = _
      simp only [e2]
      simp only [e1]
      rw [integral_neg, neg_div]

/-- **THE DERIVATIVE OF THE LOGARITHM OF THE WEIGHT OF A LEVEL IN THE COUPLING**: the block of
    Wilson's action at the level less the divergence of a smooth field; `s` is the plaquette
    function. -/
theorem exists_level_derivative (hq : QuatFrame φ e Q) (hu : UnitaryHom ρ) (hρ : QuatHom e Q ρ)
    {s : G → ℝ} (hs : ∀ g, s g = φ (ρ g)) {aSeq : ℕ → ℝ → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (aSeq k))
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ) (hk : k ≤ r) :
    ∃ (F : ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ)
      (Y : Link4D (scaleBox4D k Nc) → Fin 3 → ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ),
      ContDiff ℝ ∞ F ∧ (∀ ℓ i, ContDiff ℝ ∞ (Y ℓ i)) ∧
      ∀ (β : ℝ) (V : Link4D (scaleBox4D k Nc) → G),
        towerLevelWeight G s (fun k ↦ aSeq k β) β Nc r k V =
          Real.exp (-F (β, fun ℓ ↦ ρ (V ℓ))) ∧
        HasDerivAt (fun b : ℝ ↦ Real.log
            (towerLevelWeight G s (fun k ↦ aSeq k b) b Nc r k V))
          (towerBlock s (fun k ↦ aSeq k β) β Nc r (wilsonAction4D s 1) k V -
            fieldDiv e F Y (β, fun ℓ ↦ ρ (V ℓ))) β := by
  obtain rfl : s = fun g ↦ φ (ρ g) := funext hs
  obtain ⟨F, Y, R, hF, hC, hW, hR⟩ :=
    exists_level_change hq hu hρ ha Nc r (r - k) k (by omega)
  refine ⟨F, Y, hF, hC.smooth, fun β V ↦ ⟨hW β V, ?_⟩⟩
  have h1 : (fun b : ℝ ↦ Real.log
      (towerLevelWeight G (fun g ↦ φ (ρ g)) (fun k ↦ aSeq k b) b Nc r k V)) =
        fun b ↦ -F (b, fun ℓ ↦ ρ (V ℓ)) := funext fun b ↦ by rw [hW b V, Real.log_exp]
  have h3 : HasDerivAt (fun b : ℝ ↦ F (b, fun ℓ ↦ ρ (V ℓ)))
      (fderiv ℝ F (β, fun ℓ ↦ ρ (V ℓ)) (1, 0)) β :=
    (hasFDerivAt_of_smooth hF (β, fun ℓ ↦ ρ (V ℓ))).comp_hasDerivAt β
      ((hasDerivAt_id' β).prodMk (hasDerivAt_const β fun ℓ ↦ ρ (V ℓ)))
  have h4 := hC.eq β V
  rw [hR β V] at h4
  rw [h1]
  refine h3.neg.congr_deriv ?_
  rw [h4]
  ring

end Tower

/-! ## Section 14. The ladder of SU(2) -/

section TowerSU2

/-- The plaquette function of the carrier of SU(2) is the real part of the trace. -/
theorem su2_plaq_eq (g : carrierRange su2Lie) :
    matrixPlaq su2Lie g = reTraceCLM 2 (su2Hom g) := rfl

/-- **THE LADDER OF SU(2)**: for sharpnesses that are smooth functions of the coupling, the
    logarithm of the weight of every level changes with the coupling by the mean of Wilson's action
    with the field of the level held, less the divergence of a smooth field. -/
theorem su2_exists_level_change {aSeq : ℕ → ℝ → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (aSeq k))
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ) (hk : k ≤ r) :
    ∃ (F : ℝ × (Link4D (scaleBox4D k Nc) → Mat2) → ℝ)
      (Y : Link4D (scaleBox4D k Nc) → Fin 3 → ℝ × (Link4D (scaleBox4D k Nc) → Mat2) → ℝ),
      ContDiff ℝ ∞ F ∧ (∀ ℓ i, ContDiff ℝ ∞ (Y ℓ i)) ∧
      ∀ (β : ℝ) (V : Link4D (scaleBox4D k Nc) → carrierRange su2Lie),
        towerLevelWeight (carrierRange su2Lie) (matrixPlaq su2Lie) (fun k ↦ aSeq k β) β Nc r k V =
          Real.exp (-F (β, fun ℓ ↦ su2Hom (V ℓ))) ∧
        HasDerivAt (fun b : ℝ ↦ Real.log (towerLevelWeight (carrierRange su2Lie) (matrixPlaq su2Lie)
            (fun k ↦ aSeq k b) b Nc r k V))
          (towerBlock (matrixPlaq su2Lie) (fun k ↦ aSeq k β) β Nc r
            (wilsonAction4D (matrixPlaq su2Lie) 1) k V -
              fieldDiv su2Dir F Y (β, fun ℓ ↦ su2Hom (V ℓ))) β :=
  exists_level_derivative quatFrame_su2 unitaryHom_su2 quatHom_su2 su2_plaq_eq ha Nc r k hk

end TowerSU2

end

end Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
