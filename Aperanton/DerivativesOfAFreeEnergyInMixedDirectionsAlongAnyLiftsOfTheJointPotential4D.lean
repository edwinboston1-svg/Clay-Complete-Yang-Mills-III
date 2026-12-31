/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
import Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
import Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
/-!
# The derivatives of a free energy in mixed directions, along any lifts of the joint potential

Namespace `Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The derivative along a linear field and the right moves (`linDer`, `rightField`, `leftField`,
`rightDer`, `rightDers`, root 2684); the means, covariances, cumulants and the free energy under a
weight `exp (-Φ)` (`potMean`, `potCov`, `potCum3`, `potFree`, `potFourthMoment`, root 2680); the
derivative of an integral over a compact set in a parameter (`compact_integral_deriv`,
`compact_integral_smooth`, `firstPartial`, root 1682); the Haar measure of the links.

## What it proves

`P (v, u)` is a smooth joint potential on two real finite-dimensional spaces, `ι : Ω → F` a
continuous map of a compact probability space into the second one, and

    paramFree v = - log ∫ exp (- P (v, ι ξ)) dμ (ξ).

1. `contDiff_integral_param`, `contDiff_paramMean`, `contDiff_paramFree`: THE FREE ENERGY OF A
   SMOOTH POTENTIAL IS SMOOTH ON THE WHOLE SPACE OF THE PARAMETER, and so is every mean under it.
2. `LawInvariant μ ι A`: the mean of the derivative along the linear field `u ↦ A u` is zero for
   every smooth function. `lawInvariant_add`, `lawInvariant_smul`, `lawInvariant_sum`,
   `lawInvariant_congr`: these fields are a linear space and are read on the values of the law
   alone; `lawInvariant_of_flow`: a field whose flow keeps the measure is one of them.
3. `lawInvariant_haar`: THE LINKS IN THE GAUGE OF A TREE. For the Haar measure of a finite set of
   links with the links of a set `S` at the unit, the field `U ↦ L U + U R` has the property 2 for
   all fields of directions `L`, `R` in the one-parameter subgroups with `L + R = 0` on `S`.
4. `linDer_integral_param`: THE INTEGRAL COMMUTES WITH THE DERIVATIVE ALONG EVERY LIFT: for a
   linear field `B` of the parameter and ANY field `A` with the property 2 the derivative of the
   integral along `B` is the integral of the derivative along `(B, A)`.
5. `linDer_paramMean`: THE DERIVATIVE OF A MEAN along a lift: the mean of the joint derivative less
   the covariance with the joint derivative of the potential. `linDerIs_paramCov`,
   `linDerIs_paramCumThree`: the same rule for a covariance and for a third cumulant.
6. `linDer_paramFree`, `linDer_paramFree_two`, `linDer_paramFree_three`, `linDer_paramFree_four`:
   THE DERIVATIVES OF THE FREE ENERGY UP TO THE FOURTH ORDER IN DIFFERENT DIRECTIONS, EACH WITH ITS
   OWN LIFT. With `P_i, P_ij, P_ijk` the joint derivatives,

       D₃ D₂ D₁ F = E P₁₂₃ - Cov (P₁₂, P₃) - Cov (P₁₃, P₂) - Cov (P₁, P₂₃) + the third cumulant
                    of P₁, P₂, P₃,

   and at the fourth order the mean of `P₁₂₃₄` less seven covariances, plus six third cumulants,
   less the fourth cumulant (`paramCumFour`).
7. `abs_potCum3_le_three`: the third cumulant of three functions is at most the root of the
   variance of the first times the fourth roots of the fourth centred moments of the other two.
8. `rightField_prod`, `rightDers_paramFree_three`: 6 along right moves of the parameter lifted by
   right moves of the point: the iterated derivatives of `P` along the right moves of the pairs.

## The row

Root 2680 holds the four derivatives of minus the logarithm of an integral along ONE direction and
its lift, for a potential on a set with a flow; root 995 the first two orders for the Haar
measure of the links. Here the directions are different and each has its own lift, the property of
the law that is used is one linear condition (2), and the function is smooth on the whole space of
matrix fields, as root 2684 asks of the function whose derivatives it reads.

## The constants at the values the hypotheses force

The identities hold no constant beyond the signs and the numbers 1, 2 and 6 of the cumulants. The
bound 7 holds the constant one; at a potential of the stiffness `κ` whose joint first derivatives
fluctuate by the order `κ^(1/2)` (the coefficient `κ` times a fluctuation `κ^(-1/2)`) it is
`κ^(3/2)` for general lifts, and of the order one for lifts along which the first derivative has no
part of the first order in the fluctuation, AGAINST THE QUANTITY IT STANDS BESIDE, the mean of the
third derivative, of the order `κ`.

## The controls

`P` that does not read the point: `paramFree = P (·, u)`, every joint derivative with the lift
zero is the derivative of `P`, the covariances are zero. `P (v, u) = f v + g u`: the free energy is
`f` plus a constant. The lift zero (`lawInvariant_zero`) gives the rules for a fixed measure. Two
different lifts of one direction give the same left sides: the difference of their right sides is
an identity of integration by parts for the law.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the text
(S3). Minus the logarithm of the weight of the next level is `paramFree` of the joint potential of
a step of `m` levels in the gauge of the block trees; by 6 its third and fourth derivatives along
coarse directions read the derivatives of the weight of the level up to the same order along the
lifts, and by 3 the lift may be any smooth field with its compensating gauge change on the trees.
For the chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3), the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`integral_param_eq`; `contDiff_integral_param`; `hasFDerivAt_integral_param`; `LawInvariant`;
`integrable_comp_compact`; `lawInvariant_zero`; `lawInvariant_congr`; `lawInvariant_smul`;
`lawInvariant_add`; `lawInvariant_sum`; `lawInvariant_of_flow`; `linDer_mul_fun`;
`linDer_exp_neg_fun`; `LinDerIs`; `linDerIs_add`; `linDerIs_sub`; `linDerIs_mul`;
`linDerIs_const_mul`; `linDer_integral_param`; `paramMean`; `paramFree`; `paramCov`;
`paramCumThree`; `potCumFour`; `paramCumFour`; `paramCov_eq`; `bddMeas_param`;
`contDiff_paramInt`; `contDiff_paramMean`; `contDiff_paramFree`; `paramMean_add`;
`linDer_paramMean`; `linDer_paramFree`; `linDerIs_mean`; `linDerIs_mean_two`;
`linDerIs_mean_three`; `linDerIs_paramCov`; `linDerIs_paramCumThree`; `linDer_paramFree_two`;
`linDer_paramFree_three`; `linDer_paramFree_four`; `sqrt_potMean_sq_mul_le`;
`abs_potCum3_le_three`; `rightField_prod`; `rightDers_paramFree_three`; `unitOn`;
`continuous_unitOn`; `lawInvariant_haar`.

## The domain of the statements

Real finite-dimensional normed spaces (for 8, normed algebras) for the parameter and the point, a
compact second countable space with a Borel probability measure, every smooth joint potential on
the whole product, every continuous map of the space into the second factor; for 3 every compact
second countable group with a continuous homomorphism into a complete normed algebra and every
finite set of links.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D

noncomputable section

open MeasureTheory
open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer contDiff_linDer linDer_add_fun linDer_sub_fun linDer_const_mul_fun
    hasFDerivAt_of_smooth rightField leftField rightDer rightDers)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas potMean potCov potCum3 potFree potFourthMoment potInt_pos potMean_add potMean_const
    potMean_mul_add potMean_nonneg bddMeas_add bddMeas_mul bddMeas_const bddMeas_const_mul
    bddMeas_sub_const potCov_eq_centred potCum3_eq_centred abs_potMean_mul_le abs_potCov_le)
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
  (compact_integral_deriv compact_integral_smooth firstPartial firstPartial_smooth)

/-! ## Section 1. The integral of a smooth function of a parameter and of a point -/

/-- The integral over a compact space is an integral over its image. -/
theorem integral_param_eq {E F V Ω : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) {ι : Ω → F} (hι : Continuous ι)
    {G : E × F → V} (hG : Continuous G) (v : E) :
    ∫ ξ, G (v, ι ξ) ∂μ = ∫ u in Set.range ι, G (v, u) ∂(μ.map ι) := by
  have hm : Measurable ι := hι.measurable
  have hr : MeasurableSet (Set.range ι) := (isCompact_range hι).measurableSet
  have hc : Continuous fun u : F ↦ G (v, u) := hG.comp (continuous_const.prodMk continuous_id)
  rw [Measure.restrict_map hm hr, Set.preimage_range, Measure.restrict_univ,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]

section Integral

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ] {ι : Ω → F}

/-- **The integral of a smooth function of a parameter and of a point of a compact space is a
    smooth function of the parameter.** -/
theorem contDiff_integral_param (hι : Continuous ι) {G : E × F → V} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun v ↦ ∫ ξ, G (v, ι ξ) ∂μ := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  have e : (fun v ↦ ∫ ξ, G (v, ι ξ) ∂μ) =
      fun v ↦ ∫ u in Set.range ι, G (v, u) ∂(μ.map ι) :=
    funext (integral_param_eq μ hι hG.continuous)
  rw [e]
  exact compact_integral_smooth (isCompact_range hι) hG

theorem hasFDerivAt_integral_param (hι : Continuous ι) {G : E × F → V} (hG : ContDiff ℝ ∞ G)
    (v : E) : HasFDerivAt (fun w ↦ ∫ ξ, G (w, ι ξ) ∂μ) (∫ ξ, firstPartial G (v, ι ξ) ∂μ) v := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  have e : (fun v ↦ ∫ ξ, G (v, ι ξ) ∂μ) =
      fun v ↦ ∫ u in Set.range ι, G (v, u) ∂(μ.map ι) :=
    funext (integral_param_eq μ hι hG.continuous)
  rw [e, integral_param_eq μ hι (firstPartial_smooth hG).continuous v]
  exact compact_integral_deriv (isCompact_range hι) hG v

end Integral

/-! ## Section 2. The linear fields along which a law has no mean derivative -/

/-- **A linear field `u ↦ A u` along which a law has no mean derivative**: the mean of the
    derivative along the field is zero for every smooth function. A field whose flow keeps the
    measure is one of these (`lawInvariant_of_flow`), and so are their sums. -/
def LawInvariant {F Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    (μ : Measure Ω) (ι : Ω → F) (A : F →L[ℝ] F) : Prop :=
  ∀ g : F → ℝ, ContDiff ℝ ∞ g → ∫ ξ, linDer A g (ι ξ) ∂μ = 0

/-- A continuous function on a compact space is integrable. -/
theorem integrable_comp_compact {β Ω : Type*} [NormedAddCommGroup β] [TopologicalSpace Ω]
    [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → β} (hg : Continuous g) : Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn
    hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ξ ↦ hC ξ (Set.mem_univ ξ))

theorem lawInvariant_zero {F Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] (μ : Measure Ω) (ι : Ω → F) : LawInvariant μ ι 0 := fun g _ ↦ by
  have e : ∀ ξ, linDer (0 : F →L[ℝ] F) g (ι ξ) = 0 := fun ξ ↦ map_zero (fderiv ℝ g (ι ξ))
  simp only [e, integral_zero]

/-- Two fields that agree on the values of the law. -/
theorem lawInvariant_congr {F Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → F} {A A' : F →L[ℝ] F}
    (h : ∀ ξ, A (ι ξ) = A' (ι ξ)) (hA : LawInvariant μ ι A) : LawInvariant μ ι A' :=
  fun g hg ↦ by
    have e : ∀ ξ, linDer A' g (ι ξ) = linDer A g (ι ξ) := fun ξ ↦ by
      change fderiv ℝ g (ι ξ) (A' (ι ξ)) = fderiv ℝ g (ι ξ) (A (ι ξ))
      rw [h ξ]
    simp only [e]
    exact hA g hg

theorem lawInvariant_smul {F Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → F} {A : F →L[ℝ] F}
    (hA : LawInvariant μ ι A) (c : ℝ) : LawInvariant μ ι (c • A) := fun g hg ↦ by
  have e : ∀ ξ, linDer (c • A) g (ι ξ) = c * linDer A g (ι ξ) := fun ξ ↦
    map_smul (fderiv ℝ g (ι ξ)) c (A (ι ξ))
  simp only [e]
  rw [integral_const_mul, hA g hg, mul_zero]

section Law

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Ω → F}

theorem lawInvariant_add (hι : Continuous ι) {A A' : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (hA' : LawInvariant μ ι A') : LawInvariant μ ι (A + A') := by
  intro g hg
  have e : ∀ ξ, linDer (A + A') g (ι ξ) = linDer A g (ι ξ) + linDer A' g (ι ξ) :=
    fun ξ ↦ map_add (fderiv ℝ g (ι ξ)) (A (ι ξ)) (A' (ι ξ))
  have h1 : Integrable (fun ξ ↦ linDer A g (ι ξ)) μ :=
    integrable_comp_compact μ ((contDiff_linDer hg A).continuous.comp hι)
  have h2 : Integrable (fun ξ ↦ linDer A' g (ι ξ)) μ :=
    integrable_comp_compact μ ((contDiff_linDer hg A').continuous.comp hι)
  simp only [e]
  rw [integral_add h1 h2, hA g hg, hA' g hg, add_zero]

theorem lawInvariant_sum {κ : Type*} (hι : Continuous ι) (s : Finset κ) {A : κ → F →L[ℝ] F}
    (hA : ∀ i ∈ s, LawInvariant μ ι (A i)) : LawInvariant μ ι (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact lawInvariant_zero μ ι
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lawInvariant_add hι (hA i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

omit [SecondCountableTopology Ω] in
/-- **A linear field whose flow keeps the measure.** -/
theorem lawInvariant_of_flow (hι : Continuous ι) {A : F →L[ℝ] F} {T : ℝ → Ω → Ω}
    (hT : ∀ t, MeasurePreserving (T t) μ μ) (hT0 : ∀ ξ, ι (T 0 ξ) = ι ξ)
    (hd : ∀ ξ t, HasDerivAt (fun r : ℝ ↦ ι (T r ξ)) (A (ι (T t ξ))) t) :
    LawInvariant μ ι A := by
  intro g hg
  have hc : Continuous fun ξ ↦ g (ι ξ) := hg.continuous.comp hι
  have hc' : Continuous fun ξ ↦ linDer A g (ι ξ) := (contDiff_linDer hg A).continuous.comp hι
  obtain ⟨C₀, hC₀⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn hc'.continuousOn
  have hconst : ∀ t, ∫ ξ, g (ι (T t ξ)) ∂μ = ∫ ξ, g (ι ξ) ∂μ := fun t ↦ by
    have hm : AEStronglyMeasurable (fun ξ ↦ g (ι ξ)) (μ.map (T t)) := hc.aestronglyMeasurable
    have h := integral_map (hT t).measurable.aemeasurable hm
    rw [(hT t).map_eq] at h
    exact h.symm
  have hder : HasDerivAt (fun t : ℝ ↦ ∫ ξ, g (ι (T t ξ)) ∂μ)
      (∫ ξ, linDer A g (ι (T 0 ξ)) ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun (t : ℝ) (ξ : Ω) ↦ g (ι (T t ξ)))
      (F' := fun (t : ℝ) (ξ : Ω) ↦ linDer A g (ι (T t ξ)))
      (x₀ := 0) (bound := fun _ ↦ C) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦
        hc.aestronglyMeasurable.comp_measurePreserving (hT t))
      (Integrable.of_bound (hc.aestronglyMeasurable.comp_measurePreserving (hT 0)) C₀
        (Filter.Eventually.of_forall fun ξ ↦ hC₀ (T 0 ξ) (Set.mem_univ _)))
      (hc'.aestronglyMeasurable.comp_measurePreserving (hT 0))
      (Filter.Eventually.of_forall fun ξ t _ ↦ hC (T t ξ) (Set.mem_univ _))
      (integrable_const C)
      (Filter.Eventually.of_forall fun ξ t _ ↦
        (hasFDerivAt_of_smooth hg (ι (T t ξ))).comp_hasDerivAt t (hd ξ t))).2
  have h0 : HasDerivAt (fun t : ℝ ↦ ∫ ξ, g (ι (T t ξ)) ∂μ) 0 0 := by
    have e : (fun t : ℝ ↦ ∫ ξ, g (ι (T t ξ)) ∂μ) = fun _ ↦ ∫ ξ, g (ι ξ) ∂μ := funext hconst
    rw [e]
    exact hasDerivAt_const 0 _
  have h1 := hder.unique h0
  simp only [hT0] at h1
  exact h1

end Law

/-! ## Section 3. The integral and the derivative along a lift -/

section Algebra

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The derivative of a product along a linear field. -/
theorem linDer_mul_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (K : A →L[ℝ] A) (U : A) :
    linDer K (fun V ↦ F V * H V) U = linDer K F U * H U + F U * linDer K H U := by
  have h : HasFDerivAt (fun V ↦ F V * H V) (F U • fderiv ℝ H U + H U • fderiv ℝ F U) U :=
    (hasFDerivAt_of_smooth hF U).mul (hasFDerivAt_of_smooth hH U)
  change fderiv ℝ (fun V ↦ F V * H V) U (K U) = _
  rw [h.fderiv]
  change F U * fderiv ℝ H U (K U) + H U * fderiv ℝ F U (K U) =
    fderiv ℝ F U (K U) * H U + F U * fderiv ℝ H U (K U)
  ring

/-- The derivative of a weight `exp (-F)` along a linear field. -/
theorem linDer_exp_neg_fun {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (K : A →L[ℝ] A) (U : A) :
    linDer K (fun V ↦ Real.exp (-F V)) U = -(Real.exp (-F U) * linDer K F U) := by
  have h : HasFDerivAt (fun V ↦ Real.exp (-F V)) (Real.exp (-F U) • -fderiv ℝ F U) U :=
    (hasFDerivAt_of_smooth hF U).neg.exp
  change fderiv ℝ (fun V ↦ Real.exp (-F V)) U (K U) = _
  rw [h.fderiv]
  change Real.exp (-F U) * -(fderiv ℝ F U (K U)) = -(Real.exp (-F U) * fderiv ℝ F U (K U))
  ring

/-- `F` is smooth and its derivative along the linear field `K` at `U` is `c`. -/
def LinDerIs (K : A →L[ℝ] A) (U : A) (F : A → ℝ) (c : ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ linDer K F U = c

theorem linDerIs_add {K : A →L[ℝ] A} {U : A} {F H : A → ℝ} {c d : ℝ} (h : LinDerIs K U F c)
    (h' : LinDerIs K U H d) : LinDerIs K U (fun V ↦ F V + H V) (c + d) :=
  ⟨h.1.add h'.1, by rw [linDer_add_fun h.1 h'.1, h.2, h'.2]⟩

theorem linDerIs_sub {K : A →L[ℝ] A} {U : A} {F H : A → ℝ} {c d : ℝ} (h : LinDerIs K U F c)
    (h' : LinDerIs K U H d) : LinDerIs K U (fun V ↦ F V - H V) (c - d) :=
  ⟨h.1.sub h'.1, by rw [linDer_sub_fun h.1 h'.1, h.2, h'.2]⟩

theorem linDerIs_mul {K : A →L[ℝ] A} {U : A} {F H : A → ℝ} {c d : ℝ} (h : LinDerIs K U F c)
    (h' : LinDerIs K U H d) : LinDerIs K U (fun V ↦ F V * H V) (c * H U + F U * d) :=
  ⟨h.1.mul h'.1, by rw [linDer_mul_fun h.1 h'.1, h.2, h'.2]⟩

theorem linDerIs_const_mul {K : A →L[ℝ] A} {U : A} {F : A → ℝ} {c : ℝ} (h : LinDerIs K U F c)
    (a : ℝ) : LinDerIs K U (fun V ↦ a * F V) (a * c) :=
  ⟨contDiff_const.mul h.1, by rw [linDer_const_mul_fun h.1, h.2]⟩

end Algebra

section Joint

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F}

/-- **THE INTEGRAL COMMUTES WITH THE DERIVATIVE ALONG EVERY LIFT.** For a linear field `B` of the
    parameter and ANY linear field `A` of the point along which the law has no mean derivative,
    the derivative of the integral along `B` is the integral of the derivative along `(B, A)`. -/
theorem linDer_integral_param (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {G : E × F → ℝ} (hG : ContDiff ℝ ∞ G) (v : E) :
    linDer B (fun w ↦ ∫ ξ, G (w, ι ξ) ∂μ) v = ∫ ξ, linDer (B.prodMap A) G (v, ι ξ) ∂μ := by
  have hp : Continuous fun ξ ↦ (v, ι ξ) := continuous_const.prodMk hι
  have hc : Continuous fun ξ ↦ firstPartial G (v, ι ξ) :=
    (firstPartial_smooth hG).continuous.comp hp
  have hi : Integrable (fun ξ ↦ firstPartial G (v, ι ξ)) μ := integrable_comp_compact μ hc
  have e1 : linDer B (fun w ↦ ∫ ξ, G (w, ι ξ) ∂μ) v =
      ∫ ξ, firstPartial G (v, ι ξ) (B v) ∂μ := by
    change fderiv ℝ (fun w ↦ ∫ ξ, G (w, ι ξ) ∂μ) v (B v) = _
    rw [(hasFDerivAt_integral_param μ hι hG v).fderiv]
    exact ContinuousLinearMap.integral_apply hi (B v)
  have hg : ContDiff ℝ ∞ fun u : F ↦ G (v, u) := hG.comp (contDiff_prodMk_right v)
  have e2 : ∀ u : F, linDer A (fun u ↦ G (v, u)) u = fderiv ℝ G (v, u) (0, A u) := by
    intro u
    have h : HasFDerivAt (fun u : F ↦ G (v, u))
        ((fderiv ℝ G (v, u)).comp (ContinuousLinearMap.inr ℝ E F)) u :=
      (hasFDerivAt_of_smooth hG (v, u)).comp u (hasFDerivAt_prodMk_right v u)
    change fderiv ℝ (fun u : F ↦ G (v, u)) u (A u) = _
    rw [h.fderiv]
    rfl
  have e3 : ∀ ξ, linDer (B.prodMap A) G (v, ι ξ) =
      firstPartial G (v, ι ξ) (B v) + linDer A (fun u ↦ G (v, u)) (ι ξ) := by
    intro ξ
    rw [e2]
    change fderiv ℝ G (v, ι ξ) (B v, A (ι ξ)) =
      fderiv ℝ G (v, ι ξ) (B v, 0) + fderiv ℝ G (v, ι ξ) (0, A (ι ξ))
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have i1 : Integrable (fun ξ ↦ firstPartial G (v, ι ξ) (B v)) μ :=
    integrable_comp_compact μ (hc.clm_apply continuous_const)
  have i2 : Integrable (fun ξ ↦ linDer A (fun u ↦ G (v, u)) (ι ξ)) μ :=
    integrable_comp_compact μ ((contDiff_linDer hg A).continuous.comp hι)
  simp only [e3]
  rw [integral_add i1 i2, hA _ hg, add_zero, e1]

end Joint

/-! ## Section 4. The means, the covariances and the cumulants as functions of the parameter -/

section Definitions

variable {E F Ω : Type*} [MeasurableSpace Ω]

/-- **The mean of `Q (v, ·)` under the weight `exp (-P (v, ·))`**, as a function of `v`. -/
def paramMean (μ : Measure Ω) (ι : Ω → F) (P Q : E × F → ℝ) (v : E) : ℝ :=
  potMean μ (fun ξ ↦ P (v, ι ξ)) fun ξ ↦ Q (v, ι ξ)

/-- **The free energy of the potential `P (v, ·)`**, as a function of `v`. -/
def paramFree (μ : Measure Ω) (ι : Ω → F) (P : E × F → ℝ) (v : E) : ℝ :=
  potFree μ fun ξ ↦ P (v, ι ξ)

/-- The covariance of two functions, as a function of the parameter. -/
def paramCov (μ : Measure Ω) (ι : Ω → F) (P Q R : E × F → ℝ) (v : E) : ℝ :=
  paramMean μ ι P (fun z ↦ Q z * R z) v - paramMean μ ι P Q v * paramMean μ ι P R v

/-- The third cumulant of three functions, as a function of the parameter. -/
def paramCumThree (μ : Measure Ω) (ι : Ω → F) (P Q R S : E × F → ℝ) (v : E) : ℝ :=
  paramMean μ ι P (fun z ↦ Q z * R z * S z) v -
    paramMean μ ι P (fun z ↦ Q z * R z) v * paramMean μ ι P S v -
    paramMean μ ι P (fun z ↦ Q z * S z) v * paramMean μ ι P R v -
    paramMean μ ι P (fun z ↦ R z * S z) v * paramMean μ ι P Q v +
    2 * paramMean μ ι P Q v * paramMean μ ι P R v * paramMean μ ι P S v

/-- The fourth cumulant of four functions under the weight `exp (-Φ)`. -/
def potCumFour (μ : Measure Ω) (Φ A B C D : Ω → ℝ) : ℝ :=
  potMean μ Φ (fun ξ ↦ A ξ * B ξ * C ξ * D ξ) -
    potMean μ Φ (fun ξ ↦ A ξ * B ξ * C ξ) * potMean μ Φ D -
    potMean μ Φ (fun ξ ↦ A ξ * B ξ * D ξ) * potMean μ Φ C -
    potMean μ Φ (fun ξ ↦ A ξ * C ξ * D ξ) * potMean μ Φ B -
    potMean μ Φ (fun ξ ↦ B ξ * C ξ * D ξ) * potMean μ Φ A -
    potMean μ Φ (fun ξ ↦ A ξ * B ξ) * potMean μ Φ (fun ξ ↦ C ξ * D ξ) -
    potMean μ Φ (fun ξ ↦ A ξ * C ξ) * potMean μ Φ (fun ξ ↦ B ξ * D ξ) -
    potMean μ Φ (fun ξ ↦ A ξ * D ξ) * potMean μ Φ (fun ξ ↦ B ξ * C ξ) +
    2 * (potMean μ Φ (fun ξ ↦ A ξ * B ξ) * potMean μ Φ C * potMean μ Φ D +
      potMean μ Φ (fun ξ ↦ A ξ * C ξ) * potMean μ Φ B * potMean μ Φ D +
      potMean μ Φ (fun ξ ↦ A ξ * D ξ) * potMean μ Φ B * potMean μ Φ C +
      potMean μ Φ (fun ξ ↦ B ξ * C ξ) * potMean μ Φ A * potMean μ Φ D +
      potMean μ Φ (fun ξ ↦ B ξ * D ξ) * potMean μ Φ A * potMean μ Φ C +
      potMean μ Φ (fun ξ ↦ C ξ * D ξ) * potMean μ Φ A * potMean μ Φ B) -
    6 * (potMean μ Φ A * potMean μ Φ B * potMean μ Φ C * potMean μ Φ D)

/-- The fourth cumulant of four functions, as a function of the parameter. -/
def paramCumFour (μ : Measure Ω) (ι : Ω → F) (P Q R S T : E × F → ℝ) (v : E) : ℝ :=
  potCumFour μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ Q (v, ι ξ)) (fun ξ ↦ R (v, ι ξ))
    (fun ξ ↦ S (v, ι ξ)) fun ξ ↦ T (v, ι ξ)

/-- The covariance and the third cumulant are those of the means at the parameter. -/
theorem paramCov_eq (μ : Measure Ω) (ι : Ω → F) (P Q R S : E × F → ℝ) (v : E) :
    paramCov μ ι P Q R v = potCov μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ Q (v, ι ξ))
        (fun ξ ↦ R (v, ι ξ)) ∧
      paramCumThree μ ι P Q R S v = potCum3 μ (fun ξ ↦ P (v, ι ξ)) (fun ξ ↦ Q (v, ι ξ))
        (fun ξ ↦ R (v, ι ξ)) fun ξ ↦ S (v, ι ξ) := ⟨rfl, rfl⟩

end Definitions

/-- A continuous function of the parameter and of the point is bounded and measurable at each
    parameter. -/
theorem bddMeas_param {E F Ω : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ι : Ω → F}
    (hι : Continuous ι) {Q : E × F → ℝ} (hQ : Continuous Q) (v : E) :
    BddMeas fun ξ ↦ Q (v, ι ξ) := by
  have hc : Continuous fun ξ ↦ Q (v, ι ξ) := hQ.comp (continuous_const.prodMk hι)
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨hc.measurable, C, fun ξ ↦ by
    rw [← Real.norm_eq_abs]
    exact hC ξ (Set.mem_univ ξ)⟩

section Means

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F}

theorem contDiff_paramInt (hι : Continuous ι) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun v ↦ ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ :=
  contDiff_integral_param μ hι (G := fun z ↦ Real.exp (-P z)) hP.neg.exp

theorem contDiff_paramMean (hι : Continuous ι) {P Q : E × F → ℝ} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (paramMean μ ι P Q) := by
  have hN : ContDiff ℝ ∞ fun v ↦ ∫ ξ, Real.exp (-P (v, ι ξ)) * Q (v, ι ξ) ∂μ :=
    contDiff_integral_param μ hι (G := fun z ↦ Real.exp (-P z) * Q z) (hP.neg.exp.mul hQ)
  exact hN.div (contDiff_paramInt hι hP) fun v ↦
    (potInt_pos μ (bddMeas_param hι hP.continuous v)).ne'

/-- **THE FREE ENERGY OF A SMOOTH POTENTIAL IS A SMOOTH FUNCTION OF THE PARAMETER.** -/
theorem contDiff_paramFree (hι : Continuous ι) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (paramFree μ ι P) :=
  ((contDiff_paramInt hι hP).log fun v ↦
    (potInt_pos μ (bddMeas_param hι hP.continuous v)).ne').neg

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem paramMean_add (hι : Continuous ι) {P Q R : E × F → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hR : Continuous R) (v : E) :
    paramMean μ ι P (fun z ↦ Q z + R z) v = paramMean μ ι P Q v + paramMean μ ι P R v :=
  potMean_add μ (bddMeas_param hι hP v) (bddMeas_param hι hQ v) (bddMeas_param hι hR v)

variable [SecondCountableTopology Ω]

/-- **THE DERIVATIVE OF A MEAN ALONG A LIFT**: the mean of the joint derivative of the function
    less the covariance of the function with the joint derivative of the potential. -/
theorem linDer_paramMean (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (v : E) :
    linDer B (paramMean μ ι P Q) v =
      paramMean μ ι P (linDer (B.prodMap A) Q) v -
        paramCov μ ι P Q (linDer (B.prodMap A) P) v := by
  set K : E × F →L[ℝ] E × F := B.prodMap A with hK
  have hE : ContDiff ℝ ∞ fun z ↦ Real.exp (-P z) := hP.neg.exp
  have hDQ := contDiff_linDer hQ K
  have hDP := contDiff_linDer hP K
  have hp : Continuous fun ξ ↦ (v, ι ξ) := continuous_const.prodMk hι
  have hz : ∀ w, 0 < ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ := fun w ↦
    potInt_pos μ (bddMeas_param hι hP.continuous w)
  have dZ : linDer B (fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ) v =
      -∫ ξ, Real.exp (-P (v, ι ξ)) * linDer K P (v, ι ξ) ∂μ := by
    refine (linDer_integral_param hι hA B hE v).trans ?_
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ linDer_exp_neg_fun hP K _)
  have dN : linDer B (fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) * Q (w, ι ξ) ∂μ) v =
      (∫ ξ, Real.exp (-P (v, ι ξ)) * linDer K Q (v, ι ξ) ∂μ) -
        ∫ ξ, Real.exp (-P (v, ι ξ)) * (Q (v, ι ξ) * linDer K P (v, ι ξ)) ∂μ := by
    refine (linDer_integral_param hι hA B (hE.mul hQ) v).trans ?_
    have i1 : Integrable (fun ξ ↦ Real.exp (-P (v, ι ξ)) * linDer K Q (v, ι ξ)) μ :=
      integrable_comp_compact μ ((hE.continuous.mul hDQ.continuous).comp hp)
    have i2 : Integrable (fun ξ ↦ Real.exp (-P (v, ι ξ)) *
        (Q (v, ι ξ) * linDer K P (v, ι ξ))) μ :=
      integrable_comp_compact μ
        ((hE.continuous.mul (hQ.continuous.mul hDP.continuous)).comp hp)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change linDer K (fun z ↦ Real.exp (-P z) * Q z) (v, ι ξ) = _
    rw [linDer_mul_fun hE hQ, linDer_exp_neg_fun hP]
    ring
  have hprod : (fun w ↦ paramMean μ ι P Q w * ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ) =
      fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) * Q (w, ι ξ) ∂μ :=
    funext fun w ↦ div_mul_cancel₀ _ (hz w).ne'
  have h2 := linDer_mul_fun (contDiff_paramMean (μ := μ) hι hP hQ)
    (contDiff_paramInt (μ := μ) hι hP) B v
  rw [hprod, dN, dZ] at h2
  have m : ∀ R : E × F → ℝ, paramMean μ ι P R v * ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ =
      ∫ ξ, Real.exp (-P (v, ι ξ)) * R (v, ι ξ) ∂μ := fun R ↦ div_mul_cancel₀ _ (hz v).ne'
  have c1 := m (linDer K Q)
  have c2 := m fun z ↦ Q z * linDer K P z
  have c3 := m (linDer K P)
  refine mul_right_cancel₀ (hz v).ne' ?_
  unfold paramCov
  linear_combination (-1 : ℝ) * h2 - c1 + c2 - paramMean μ ι P Q v * c3

/-- **THE FIRST DERIVATIVE OF THE FREE ENERGY** is the mean of the joint derivative of the
    potential, along every lift. -/
theorem linDer_paramFree (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (v : E) :
    linDer B (paramFree μ ι P) v = paramMean μ ι P (linDer (B.prodMap A) P) v := by
  have hz : ∀ w, 0 < ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ := fun w ↦
    potInt_pos μ (bddMeas_param hι hP.continuous w)
  have hE : ContDiff ℝ ∞ fun z ↦ Real.exp (-P z) := hP.neg.exp
  have dZ : linDer B (fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ) v =
      -∫ ξ, Real.exp (-P (v, ι ξ)) * linDer (B.prodMap A) P (v, ι ξ) ∂μ := by
    refine (linDer_integral_param hι hA B hE v).trans ?_
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ linDer_exp_neg_fun hP _ _)
  have e : (fun w ↦ Real.exp (-paramFree μ ι P w)) =
      fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ := funext fun w ↦ by
    change Real.exp (- -Real.log (∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ)) = _
    rw [neg_neg, Real.exp_log (hz w)]
  have h := linDer_exp_neg_fun (contDiff_paramFree (μ := μ) hι hP) B v
  have ev : Real.exp (-paramFree μ ι P v) = ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ := congrFun e v
  rw [e, dZ, ev, neg_inj] at h
  change linDer B (paramFree μ ι P) v =
    (∫ ξ, Real.exp (-P (v, ι ξ)) * linDer (B.prodMap A) P (v, ι ξ) ∂μ) /
      ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ
  rw [h, mul_div_cancel_left₀ _ (hz v).ne']

/-! ## Section 5. The derivatives of the covariance and of the third cumulant along a lift -/

theorem linDerIs_mean (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (v : E) :
    LinDerIs B v (paramMean μ ι P Q) (paramMean μ ι P (linDer (B.prodMap A) Q) v -
      paramCov μ ι P Q (linDer (B.prodMap A) P) v) :=
  ⟨contDiff_paramMean hι hP hQ, linDer_paramMean hι hA B hP hQ v⟩

theorem linDerIs_mean_two (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q R : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (v : E) :
    LinDerIs B v (paramMean μ ι P fun z ↦ Q z * R z)
      (paramMean μ ι P (fun z ↦ linDer (B.prodMap A) Q z * R z) v +
        paramMean μ ι P (fun z ↦ Q z * linDer (B.prodMap A) R z) v -
        paramCov μ ι P (fun z ↦ Q z * R z) (linDer (B.prodMap A) P) v) := by
  have h := linDerIs_mean hι hA B hP (hQ.mul hR) v
  have hDQ := contDiff_linDer hQ (B.prodMap A)
  have hDR := contDiff_linDer hR (B.prodMap A)
  have e : linDer (B.prodMap A) (fun z ↦ Q z * R z) =
      fun z ↦ linDer (B.prodMap A) Q z * R z + Q z * linDer (B.prodMap A) R z :=
    funext fun z ↦ linDer_mul_fun hQ hR _ z
  rw [e, paramMean_add hι hP.continuous (hDQ.mul hR).continuous (hQ.mul hDR).continuous] at h
  exact h

theorem linDerIs_mean_three (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q R S : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) (v : E) :
    LinDerIs B v (paramMean μ ι P fun z ↦ Q z * R z * S z)
      (paramMean μ ι P (fun z ↦ linDer (B.prodMap A) Q z * R z * S z) v +
        paramMean μ ι P (fun z ↦ Q z * linDer (B.prodMap A) R z * S z) v +
        paramMean μ ι P (fun z ↦ Q z * R z * linDer (B.prodMap A) S z) v -
        paramCov μ ι P (fun z ↦ Q z * R z * S z) (linDer (B.prodMap A) P) v) := by
  have h := linDerIs_mean_two hι hA B hP (hQ.mul hR) hS v
  have hDQ := contDiff_linDer hQ (B.prodMap A)
  have hDR := contDiff_linDer hR (B.prodMap A)
  have e : (fun z ↦ linDer (B.prodMap A) (fun z ↦ Q z * R z) z * S z) =
      fun z ↦ linDer (B.prodMap A) Q z * R z * S z + Q z * linDer (B.prodMap A) R z * S z :=
    funext fun z ↦ by rw [linDer_mul_fun hQ hR, add_mul]
  rw [e, paramMean_add hι hP.continuous ((hDQ.mul hR).mul hS).continuous
    ((hQ.mul hDR).mul hS).continuous] at h
  exact h

/-- **THE DERIVATIVE OF A COVARIANCE ALONG A LIFT**: the covariances with one entry
    differentiated, less the third cumulant with the joint derivative of the potential. -/
theorem linDerIs_paramCov (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q R : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (v : E) :
    LinDerIs B v (paramCov μ ι P Q R) (paramCov μ ι P (linDer (B.prodMap A) Q) R v +
      paramCov μ ι P Q (linDer (B.prodMap A) R) v -
      paramCumThree μ ι P Q R (linDer (B.prodMap A) P) v) := by
  have h := linDerIs_sub (linDerIs_mean_two hι hA B hP hQ hR v)
    (linDerIs_mul (linDerIs_mean hι hA B hP hQ v) (linDerIs_mean hι hA B hP hR v))
  refine ⟨h.1, h.2.trans ?_⟩
  unfold paramCumThree paramCov
  ring

/-- **THE DERIVATIVE OF A THIRD CUMULANT ALONG A LIFT**: the third cumulants with one entry
    differentiated, less the fourth cumulant with the joint derivative of the potential. -/
theorem linDerIs_paramCumThree (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P Q R S : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) (v : E) :
    LinDerIs B v (paramCumThree μ ι P Q R S)
      (paramCumThree μ ι P (linDer (B.prodMap A) Q) R S v +
        paramCumThree μ ι P Q (linDer (B.prodMap A) R) S v +
        paramCumThree μ ι P Q R (linDer (B.prodMap A) S) v -
        paramCumFour μ ι P Q R S (linDer (B.prodMap A) P) v) := by
  have mQ := linDerIs_mean hι hA B hP hQ v
  have mR := linDerIs_mean hι hA B hP hR v
  have mS := linDerIs_mean hι hA B hP hS v
  have h := linDerIs_add (linDerIs_sub (linDerIs_sub (linDerIs_sub
    (linDerIs_mean_three hι hA B hP hQ hR hS v)
    (linDerIs_mul (linDerIs_mean_two hι hA B hP hQ hR v) mS))
    (linDerIs_mul (linDerIs_mean_two hι hA B hP hQ hS v) mR))
    (linDerIs_mul (linDerIs_mean_two hι hA B hP hR hS v) mQ))
    (linDerIs_mul (linDerIs_mul (linDerIs_const_mul mQ 2) mR) mS)
  refine ⟨h.1, h.2.trans ?_⟩
  have e4 : paramCumFour μ ι P Q R S (linDer (B.prodMap A) P) v =
      paramMean μ ι P (fun z ↦ Q z * R z * S z * linDer (B.prodMap A) P z) v -
        paramMean μ ι P (fun z ↦ Q z * R z * S z) v *
          paramMean μ ι P (linDer (B.prodMap A) P) v -
        paramMean μ ι P (fun z ↦ Q z * R z * linDer (B.prodMap A) P z) v *
          paramMean μ ι P S v -
        paramMean μ ι P (fun z ↦ Q z * S z * linDer (B.prodMap A) P z) v *
          paramMean μ ι P R v -
        paramMean μ ι P (fun z ↦ R z * S z * linDer (B.prodMap A) P z) v *
          paramMean μ ι P Q v -
        paramMean μ ι P (fun z ↦ Q z * R z) v *
          paramMean μ ι P (fun z ↦ S z * linDer (B.prodMap A) P z) v -
        paramMean μ ι P (fun z ↦ Q z * S z) v *
          paramMean μ ι P (fun z ↦ R z * linDer (B.prodMap A) P z) v -
        paramMean μ ι P (fun z ↦ Q z * linDer (B.prodMap A) P z) v *
          paramMean μ ι P (fun z ↦ R z * S z) v +
        2 * (paramMean μ ι P (fun z ↦ Q z * R z) v * paramMean μ ι P S v *
            paramMean μ ι P (linDer (B.prodMap A) P) v +
          paramMean μ ι P (fun z ↦ Q z * S z) v * paramMean μ ι P R v *
            paramMean μ ι P (linDer (B.prodMap A) P) v +
          paramMean μ ι P (fun z ↦ Q z * linDer (B.prodMap A) P z) v *
            paramMean μ ι P R v * paramMean μ ι P S v +
          paramMean μ ι P (fun z ↦ R z * S z) v * paramMean μ ι P Q v *
            paramMean μ ι P (linDer (B.prodMap A) P) v +
          paramMean μ ι P (fun z ↦ R z * linDer (B.prodMap A) P z) v *
            paramMean μ ι P Q v * paramMean μ ι P S v +
          paramMean μ ι P (fun z ↦ S z * linDer (B.prodMap A) P z) v *
            paramMean μ ι P Q v * paramMean μ ι P R v) -
        6 * (paramMean μ ι P Q v * paramMean μ ι P R v * paramMean μ ι P S v *
          paramMean μ ι P (linDer (B.prodMap A) P) v) := rfl
  rw [e4]
  unfold paramCumThree paramCov
  ring

/-! ## Section 6. The derivatives of the free energy up to the fourth order, mixed directions -/

/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY, MIXED DIRECTIONS AND ANY LIFTS.** -/
theorem linDer_paramFree_two (hι : Continuous ι) {A₁ A₂ : F →L[ℝ] F}
    (hA₁ : LawInvariant μ ι A₁) (hA₂ : LawInvariant μ ι A₂) (B₁ B₂ : E →L[ℝ] E)
    {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (v : E) :
    linDer B₂ (linDer B₁ (paramFree μ ι P)) v =
      paramMean μ ι P (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P)) v -
        paramCov μ ι P (linDer (B₁.prodMap A₁) P) (linDer (B₂.prodMap A₂) P) v := by
  have e : linDer B₁ (paramFree μ ι P) = paramMean μ ι P (linDer (B₁.prodMap A₁) P) :=
    funext fun w ↦ linDer_paramFree hι hA₁ B₁ hP w
  rw [e]
  exact linDer_paramMean hι hA₂ B₂ hP (contDiff_linDer hP _) v

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY, MIXED DIRECTIONS AND ANY LIFTS.** With `D_i` the
    joint derivative along the direction and its lift: the mean of `D₃ D₂ D₁ P`, less the three
    covariances of a second joint derivative with a first one, plus the third cumulant of the
    first ones. -/
theorem linDer_paramFree_three (hι : Continuous ι) {A₁ A₂ A₃ : F →L[ℝ] F}
    (hA₁ : LawInvariant μ ι A₁) (hA₂ : LawInvariant μ ι A₂) (hA₃ : LawInvariant μ ι A₃)
    (B₁ B₂ B₃ : E →L[ℝ] E) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (v : E) :
    linDer B₃ (linDer B₂ (linDer B₁ (paramFree μ ι P))) v =
      paramMean μ ι P
          (linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P))) v -
        paramCov μ ι P (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P))
          (linDer (B₃.prodMap A₃) P) v -
        (paramCov μ ι P (linDer (B₃.prodMap A₃) (linDer (B₁.prodMap A₁) P))
            (linDer (B₂.prodMap A₂) P) v +
          paramCov μ ι P (linDer (B₁.prodMap A₁) P)
            (linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂) P)) v -
          paramCumThree μ ι P (linDer (B₁.prodMap A₁) P) (linDer (B₂.prodMap A₂) P)
            (linDer (B₃.prodMap A₃) P) v) := by
  have e : linDer B₂ (linDer B₁ (paramFree μ ι P)) = fun w ↦
      paramMean μ ι P (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P)) w -
        paramCov μ ι P (linDer (B₁.prodMap A₁) P) (linDer (B₂.prodMap A₂) P) w :=
    funext fun w ↦ linDer_paramFree_two hι hA₁ hA₂ B₁ B₂ hP w
  have h1 := contDiff_linDer hP (B₁.prodMap A₁)
  have h2 := contDiff_linDer hP (B₂.prodMap A₂)
  rw [e]
  exact (linDerIs_sub (linDerIs_mean hι hA₃ B₃ hP (contDiff_linDer h1 _) v)
    (linDerIs_paramCov hι hA₃ B₃ hP h1 h2 v)).2

/-- **THE FOURTH DERIVATIVE OF THE FREE ENERGY, MIXED DIRECTIONS AND ANY LIFTS**: the mean of the
    fourth joint derivative, less the seven covariances of the joint derivatives of the two parts
    of a splitting in two, plus the six third cumulants, less the fourth cumulant. -/
theorem linDer_paramFree_four (hι : Continuous ι) {A₁ A₂ A₃ A₄ : F →L[ℝ] F}
    (hA₁ : LawInvariant μ ι A₁) (hA₂ : LawInvariant μ ι A₂) (hA₃ : LawInvariant μ ι A₃)
    (hA₄ : LawInvariant μ ι A₄) (B₁ B₂ B₃ B₄ : E →L[ℝ] E) {P : E × F → ℝ}
    (hP : ContDiff ℝ ∞ P) (v : E) :
    linDer B₄ (linDer B₃ (linDer B₂ (linDer B₁ (paramFree μ ι P)))) v =
      (paramMean μ ι P (linDer (B₄.prodMap A₄) (linDer (B₃.prodMap A₃)
            (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P)))) v -
          paramCov μ ι P (linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂)
            (linDer (B₁.prodMap A₁) P))) (linDer (B₄.prodMap A₄) P) v -
        (paramCov μ ι P (linDer (B₄.prodMap A₄) (linDer (B₂.prodMap A₂)
              (linDer (B₁.prodMap A₁) P))) (linDer (B₃.prodMap A₃) P) v +
            paramCov μ ι P (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P))
              (linDer (B₄.prodMap A₄) (linDer (B₃.prodMap A₃) P)) v -
          paramCumThree μ ι P (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P))
            (linDer (B₃.prodMap A₃) P) (linDer (B₄.prodMap A₄) P) v)) -
      ((paramCov μ ι P (linDer (B₄.prodMap A₄) (linDer (B₃.prodMap A₃)
              (linDer (B₁.prodMap A₁) P))) (linDer (B₂.prodMap A₂) P) v +
            paramCov μ ι P (linDer (B₃.prodMap A₃) (linDer (B₁.prodMap A₁) P))
              (linDer (B₄.prodMap A₄) (linDer (B₂.prodMap A₂) P)) v -
            paramCumThree μ ι P (linDer (B₃.prodMap A₃) (linDer (B₁.prodMap A₁) P))
              (linDer (B₂.prodMap A₂) P) (linDer (B₄.prodMap A₄) P) v) +
          (paramCov μ ι P (linDer (B₄.prodMap A₄) (linDer (B₁.prodMap A₁) P))
                (linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂) P)) v +
              paramCov μ ι P (linDer (B₁.prodMap A₁) P) (linDer (B₄.prodMap A₄)
                (linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂) P))) v -
            paramCumThree μ ι P (linDer (B₁.prodMap A₁) P)
              (linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂) P))
              (linDer (B₄.prodMap A₄) P) v) -
        (paramCumThree μ ι P (linDer (B₄.prodMap A₄) (linDer (B₁.prodMap A₁) P))
                (linDer (B₂.prodMap A₂) P) (linDer (B₃.prodMap A₃) P) v +
              paramCumThree μ ι P (linDer (B₁.prodMap A₁) P)
                (linDer (B₄.prodMap A₄) (linDer (B₂.prodMap A₂) P))
                (linDer (B₃.prodMap A₃) P) v +
            paramCumThree μ ι P (linDer (B₁.prodMap A₁) P) (linDer (B₂.prodMap A₂) P)
              (linDer (B₄.prodMap A₄) (linDer (B₃.prodMap A₃) P)) v -
          paramCumFour μ ι P (linDer (B₁.prodMap A₁) P) (linDer (B₂.prodMap A₂) P)
            (linDer (B₃.prodMap A₃) P) (linDer (B₄.prodMap A₄) P) v)) := by
  have h1 := contDiff_linDer hP (B₁.prodMap A₁)
  have h2 := contDiff_linDer hP (B₂.prodMap A₂)
  have h3 := contDiff_linDer hP (B₃.prodMap A₃)
  have h21 := contDiff_linDer h1 (B₂.prodMap A₂)
  have h31 := contDiff_linDer h1 (B₃.prodMap A₃)
  have h32 := contDiff_linDer h2 (B₃.prodMap A₃)
  have h321 := contDiff_linDer h21 (B₃.prodMap A₃)
  have e := funext fun w ↦ linDer_paramFree_three hι hA₁ hA₂ hA₃ B₁ B₂ B₃ hP w
  rw [e]
  exact (linDerIs_sub
    (linDerIs_sub (linDerIs_mean hι hA₄ B₄ hP h321 v) (linDerIs_paramCov hι hA₄ B₄ hP h21 h3 v))
    (linDerIs_sub (linDerIs_add (linDerIs_paramCov hι hA₄ B₄ hP h31 h2 v)
        (linDerIs_paramCov hι hA₄ B₄ hP h1 h32 v))
      (linDerIs_paramCumThree hι hA₄ B₄ hP h1 h2 h3 v))).2

end Means

/-! ## Section 7. The bounds of the cumulants of different functions -/

section Bounds

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sqrt_potMean_sq_mul_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ B C : Ω → ℝ}
    (hΦ : BddMeas Φ) (hB : BddMeas B) (hC : BddMeas C) :
    √(potMean μ Φ fun ξ ↦ B ξ * C ξ * (B ξ * C ξ)) ≤
      √(√(potMean μ Φ fun ξ ↦ B ξ * B ξ * (B ξ * B ξ)) *
        √(potMean μ Φ fun ξ ↦ C ξ * C ξ * (C ξ * C ξ))) := by
  refine Real.sqrt_le_sqrt ?_
  have h := abs_potMean_mul_le μ hΦ (bddMeas_mul hB hB) (bddMeas_mul hC hC)
  have e : (fun ξ ↦ B ξ * C ξ * (B ξ * C ξ)) = fun ξ ↦ B ξ * B ξ * (C ξ * C ξ) :=
    funext fun ξ ↦ by ring
  rw [e]
  exact (le_abs_self _).trans h

/-- **THE THIRD CUMULANT OF THREE FUNCTIONS**: from the variance of the first and the fourth
    centred moments of the other two. -/
theorem abs_potCum3_le_three (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B C : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) (hC : BddMeas C) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hVA : potCov μ Φ A A ≤ a ^ 2)
    (hMB : potFourthMoment μ Φ B ≤ b ^ 4) (hMC : potFourthMoment μ Φ C ≤ c ^ 4) :
    |potCum3 μ Φ A B C| ≤ a * (b * c) := by
  have cA := bddMeas_sub_const hA (potMean μ Φ A)
  have cB := bddMeas_sub_const hB (potMean μ Φ B)
  have cC := bddMeas_sub_const hC (potMean μ Φ C)
  rw [potCum3_eq_centred μ hΦ hA hB hC]
  refine (abs_potMean_mul_le μ hΦ cA (bddMeas_mul cB cC)).trans ?_
  rw [← potCov_eq_centred μ hΦ hA hA]
  refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) ha
  · exact (Real.sqrt_le_sqrt hVA).trans (le_of_eq (Real.sqrt_sq ha))
  · refine (sqrt_potMean_sq_mul_le μ hΦ cB cC).trans ?_
    have s : ∀ {x m : ℝ}, 0 ≤ x → m ≤ x ^ 4 → √m ≤ x ^ 2 := fun {x m} _ hm ↦
      (Real.sqrt_le_sqrt (hm.trans (le_of_eq (by ring : x ^ 4 = (x ^ 2) ^ 2)))).trans
        (le_of_eq (Real.sqrt_sq (sq_nonneg x)))
    have h1 := mul_le_mul (s hb hMB) (s hc hMC) (Real.sqrt_nonneg _) (sq_nonneg b)
    have h2 := Real.sqrt_le_sqrt h1
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hb hc)] at h2
    exact h2

end Bounds

/-! ## Section 8. The right moves of the parameter -/

section RightMoves

variable {E F : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormedRing F] [NormedAlgebra ℝ F]

/-- A right move of the parameter with a right move of the point is a right move of the pair. -/
theorem rightField_prod (X : E) (Y : F) :
    (rightField X).prodMap (rightField Y) = rightField ((X, Y) : E × F) := by
  ext z <;> rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F}

/-- **The three derivatives of the free energy along right moves, lifted by right moves**: the
    joint derivatives are the iterated derivatives of the potential along the right moves of the
    pairs. -/
theorem rightDers_paramFree_three (hι : Continuous ι) {X₁ X₂ X₃ : E} {Y₁ Y₂ Y₃ : F}
    (hY₁ : LawInvariant μ ι (rightField Y₁)) (hY₂ : LawInvariant μ ι (rightField Y₂))
    (hY₃ : LawInvariant μ ι (rightField Y₃)) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (V : E) :
    rightDer X₁ (paramFree μ ι P) V = paramMean μ ι P (rightDer (X₁, Y₁) P) V ∧
      rightDers [X₂, X₁] (paramFree μ ι P) V =
        paramMean μ ι P (rightDers [(X₂, Y₂), (X₁, Y₁)] P) V -
          paramCov μ ι P (rightDer (X₁, Y₁) P) (rightDer (X₂, Y₂) P) V ∧
      rightDers [X₃, X₂, X₁] (paramFree μ ι P) V =
        paramMean μ ι P (rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] P) V -
          paramCov μ ι P (rightDers [(X₂, Y₂), (X₁, Y₁)] P) (rightDer (X₃, Y₃) P) V -
          (paramCov μ ι P (rightDers [(X₃, Y₃), (X₁, Y₁)] P) (rightDer (X₂, Y₂) P) V +
            paramCov μ ι P (rightDer (X₁, Y₁) P) (rightDers [(X₃, Y₃), (X₂, Y₂)] P) V -
            paramCumThree μ ι P (rightDer (X₁, Y₁) P) (rightDer (X₂, Y₂) P)
              (rightDer (X₃, Y₃) P) V) := by
  have h1 := linDer_paramFree hι hY₁ (rightField X₁) hP V
  have h2 := linDer_paramFree_two hι hY₁ hY₂ (rightField X₁) (rightField X₂) hP V
  have h3 := linDer_paramFree_three hι hY₁ hY₂ hY₃ (rightField X₁) (rightField X₂)
    (rightField X₃) hP V
  simp only [rightField_prod] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end RightMoves

/-! ## Section 9. The Haar measure of a finite set of links, some of them fixed at the unit -/

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
  {J : Type*} [Fintype J] [DecidableEq J]

/-- **The matrices of a configuration, the links of the set `S` at the unit.** With `S` the links
    of a tree this is the field in the gauge of the tree. -/
def unitOn (S : Finset J) (ρ : G →* M) (U : J → G) : J → M :=
  fun j ↦ if j ∈ S then 1 else ρ (U j)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [NormedAlgebra ℝ M] [CompleteSpace M] [Fintype J] in
theorem continuous_unitOn (S : Finset J) {ρ : G →* M} (hρ : Continuous ρ) :
    Continuous (unitOn S ρ) := by
  refine continuous_pi fun j ↦ ?_
  unfold unitOn
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    exact continuous_const
  · simp only [hj, ↓reduceIte]
    exact hρ.comp (continuous_apply j)

omit [T2Space G] in
/-- **THE LAW OF THE LINKS WITH A SET OF LINKS AT THE UNIT HAS NO MEAN DERIVATIVE ALONG
    `U ↦ L U + U R`** for fields of directions `L`, `R` with `L + R = 0` on that set: the flow
    multiplies each link from the left and from the right by one-parameter subgroups of the
    group. With `S` empty and `L = 0` this is the right move of all links. -/
theorem lawInvariant_haar (S : Finset J) {ρ : G →* M} (hρ : Continuous ρ) {L R : J → M}
    (hS : ∀ j ∈ S, L j + R j = 0) {lam gam : ℝ → J → G}
    (hl : ∀ t j, ρ (lam t j) = NormedSpace.exp (t • L j))
    (hr : ∀ t j, ρ (gam t j) = NormedSpace.exp (t • R j)) :
    LawInvariant (Measure.pi fun _ : J ↦ probHaar G) (unitOn S ρ)
      (leftField L + rightField R) := by
  refine lawInvariant_of_flow (T := fun t U j ↦ lam t j * U j * gam t j)
    (continuous_unitOn S hρ) (fun t ↦ ?_) (fun U ↦ ?_) (fun U t ↦ ?_)
  · exact measurePreserving_pi _ _ fun j ↦
      measurePreserving_bilateral_mul G (lam t j) (gam t j)
  · funext j
    unfold unitOn
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
      rw [map_mul, map_mul, hl, hr, zero_smul, zero_smul, NormedSpace.exp_zero, one_mul,
        mul_one]
  · refine hasDerivAt_pi.mpr fun j ↦ ?_
    change HasDerivAt (fun r : ℝ ↦ unitOn S ρ (fun j ↦ lam r j * U j * gam r j) j)
      (L j * unitOn S ρ (fun j ↦ lam t j * U j * gam t j) j +
        unitOn S ρ (fun j ↦ lam t j * U j * gam t j) j * R j) t
    unfold unitOn
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      rw [mul_one, one_mul, hS j hj]
      exact hasDerivAt_const t (1 : M)
    · simp only [hj, ↓reduceIte, map_mul, hl, hr]
      have h1 := hasDerivAt_exp_smul_const' (L j) t
      have h2 := hasDerivAt_exp_smul_const (R j) t
      refine ((h1.mul_const (ρ (U j))).mul h2).congr_deriv ?_
      simp only [mul_assoc]

end Haar

end

end Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
