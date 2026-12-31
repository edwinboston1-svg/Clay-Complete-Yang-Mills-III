/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KillingBasisForceIdentity4D
import Aperanton.GaugeInvCompositeOpRG4D
import Aperanton.LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D

/-!
# Every function of a set of links that constant rotations keep has a response

Namespace `Aperanton.EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D`.

## What it binds

`Response` (root 2826): a function of one cluster whose mean and first moments vanish and whose
integrals against two legs are a sum over finitely many currents; `nearLaw` (the module
LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D); `hess`, `selfPot`, `selfForm` (the module
PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D); `LinkChart`, `linkLog`, `nearOn`,
`pointOf` (the module LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D); `UnitTurn`,
`turnDir`, `UnitForm.exists_setLifts` (the module
LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D); `adInvariant_linear_eq_zero`:
a linear form on the Lie algebra that all conjugations keep is zero; `rightDer`,
`hasDerivAt_rightMove` (root 2684).

## What it holds

1. EVERY FUNCTION WHOSE MEAN AND FIRST MOMENTS VANISH HAS A RESPONSE (`pairWeight`, `pairVec`,
   `sum_pick`, `response_of_moments`): the currents are the sums and differences of two unit
   vectors. ITS VALUE at two fields of the legs is half of the integral of the function against the
   product of the two linear forms (`integrable_mul_legs`, `two_mul_responseSum_eq`,
   `abs_responseSum_mixed_le`).
2. A map that keeps the measure, the near set and the potential keeps the law of a cluster
   (`measurePreserving_nearLaw`, `integral_comp_of_preserving`); a function less its mean, cut off
   to the near set (`centredOn`, `centredOn_of_mem`, `centredOn_of_notMem`, `integral_centredOn`,
   `abs_integral_le_of_near`, `abs_centredOn_le`, `measurable_centredOn`, `centredOn_comp`).
3. THE COORDINATES OF A LINK TURN with the matrix of the rotation (`rotMat`, `conj_basis`,
   `frobNorm_conj`, `norm_conj_sub_one`, `co_eq_frobInner`, `exp_conj_mul`, `linkLog_conj`,
   `co_conj`); no vector of coordinates but zero is fixed by all rotations (`eq_zero_of_rotMat`); so
   THE FIRST MOMENTS OF A FUNCTION THAT ALL CONSTANT ROTATIONS KEEP VANISH
   (`integral_mul_co_eq_zero`) and it has a response (`response_of_kept`).
4. THE SECOND DERIVATIVE AT THE UNIT FIELD DOES NOT SEE A CONSTANT ROTATION, for a potential that
   the constant rotations keep at the fields of the group (`rotLin`, `rotLin_apply`, `rho_mul_inv`,
   `rho_inv_mul`, `rotLin_mul`, `rotLin_inv`, `rotField`, `rotField_apply`, `rho_rotField`,
   `turnDir_pointOf`, `turnLin`, `turnDir_sum_smul`, `rotLin_exp`, `turnDir_expMove`,
   `expMove_pointOf`, `rightDer_turn`, `unitTurn_rot`, `form_eq`, `form_turn`).
5. EVERY FUNCTION OF A FEW SETS OF LINKS THAT ALL CONSTANT ROTATIONS KEEP HAS A RESPONSE under the
   law of the sets (`measurePreserving_rotField`, `mem_nearOn_rotField`, `setsNear`,
   `preimage_setsNear`, `TurnsWith`, `RotFrame`, `unitTurn_carrier`, `turnsWith_of_lifts`,
   `sum_co_turn`, `sum_pairs_turn`, `selfPot_rot`, `setsLaw`, `measurable_legs`,
   `measurable_selfPot`, `measurableSet_setsNear`, `abs_leg_le`, `isProbabilityMeasure_setsLaw`,
   `measurePreserving_setsLaw`, `setsLaw_ae`, `response_sets_of`, `response_sets`,
   `responseSum_sets_eq`).
6. The same for one set among four, the form that the law of four sets reads (`selfForm_rot`,
   `oneLaw`, `measurable_leg`, `measurable_selfForm`, `abs_one_leg_le`,
   `isProbabilityMeasure_oneLaw`, `measurePreserving_oneLaw`, `oneLaw_ae`, `response_one_of`,
   `response_one`, `responseSum_one_eq`).

## The names that this module holds

`pairWeight`; `pairVec`; `sum_pick`; `response_of_moments`; `integrable_mul_legs`;
`two_mul_responseSum_eq`; `abs_responseSum_mixed_le`; `measurePreserving_nearLaw`;
`integral_comp_of_preserving`; `centredOn`; `centredOn_of_mem`; `centredOn_of_notMem`;
`integral_centredOn`; `abs_integral_le_of_near`; `abs_centredOn_le`; `measurable_centredOn`;
`centredOn_comp`; `rotMat`; `conj_basis`; `frobNorm_conj`; `norm_conj_sub_one`; `co_eq_frobInner`;
`exp_conj_mul`; `linkLog_conj`; `co_conj`; `eq_zero_of_rotMat`; `integral_mul_co_eq_zero`;
`response_of_kept`; `rotLin`; `rotLin_apply`; `rho_mul_inv`; `rho_inv_mul`; `rotLin_mul`;
`rotLin_inv`; `rotField`; `rotField_apply`; `rho_rotField`; `turnDir_pointOf`; `turnLin`;
`turnDir_sum_smul`; `rotLin_exp`; `turnDir_expMove`; `expMove_pointOf`; `rightDer_turn`;
`unitTurn_rot`; `form_eq`; `form_turn`; `measurePreserving_rotField`; `mem_nearOn_rotField`;
`setsNear`; `preimage_setsNear`; `TurnsWith`; `RotFrame`; `unitTurn_carrier`;
`turnsWith_of_lifts`; `sum_co_turn`; `sum_pairs_turn`; `selfPot_rot`; `setsLaw`;
`measurable_legs`; `measurable_selfPot`; `measurableSet_setsNear`; `abs_leg_le`;
`isProbabilityMeasure_setsLaw`; `measurePreserving_setsLaw`; `setsLaw_ae`; `response_sets_of`;
`response_sets`; `responseSum_sets_eq`; `selfForm_rot`; `oneLaw`; `measurable_leg`;
`measurable_selfForm`; `abs_one_leg_le`; `isProbabilityMeasure_oneLaw`;
`measurePreserving_oneLaw`; `oneLaw_ae`; `response_one_of`; `response_one`; `responseSum_one_eq`.

## The domain of the statement

Every compact connected simple Lie group, every pair of finite sets of links, every smooth potential
of link fields that the constant rotations keep, every family of directions that turns with them.

## The constants at the values the hypotheses force

None is chosen: the radius of the near fields is at most `1 / 20` and inside the chart, the weights
of the currents are the second moments of the function itself.

## The row

Root 2826 has the fourth cumulant of weakly coupled clusters from their responses, and the module
LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D reads a response as a hypothesis. Here
every function that the constant rotations keep has one.

## The controls

For a function that is not kept by the rotations, a coordinate itself for one, the first moments do
not vanish and 3 is false. The forged claim states the vanishing of 3 for the square of the function
in the place of its moment.

## The field it works towards

The responses of the four blocks round four places in the four-point member of the second premise of
the end theorem of SU(2) (root 2769), and the linear response of the rest of a gauge invariant
function in one step of a chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D

open MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D (frobInner_unitary_conj)
open Aperanton.GaugeInvCompositeOpRG4D (adInvariant_linear_eq_zero)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDer hasDerivAt_rightMove)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D (expMove)
open Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D
open Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
open Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D
open Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D
open Aperanton.LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

/-! ## Section 1. A function whose mean and first moments vanish has a response -/

section Exists

variable {Y K : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : K → Y → ℝ} {Z : Y → ℝ}

/-- **(1) `pairWeight`.** The weight of the current `e_p + e_q` or `e_p - e_q`: plus or minus one
    eighth of the integral of the function against the two legs `p` and `q`. -/
def pairWeight (ν : Measure Y) (f : K → Y → ℝ) (Z : Y → ℝ) (j : (K × K) × Bool) : ℝ :=
  (if j.2 = true then 1 else -1) * ((∫ y, Z y * (f j.1.1 y * f j.1.2 y) ∂ν) / 8)

/-- **(1) `pairVec`.** The current `e_p + e_q` or `e_p - e_q`. -/
def pairVec [DecidableEq K] (j : (K × K) × Bool) (k : K) : ℝ :=
  (if k = j.1.1 then 1 else 0) + (if j.2 = true then 1 else -1) * (if k = j.1.2 then 1 else 0)

theorem sum_pick [Fintype K] [DecidableEq K] (m : K → K → ℝ) (k l : K) :
    ∑ p : K × K, m p.1 p.2 * ((if k = p.1 then (1 : ℝ) else 0) * (if l = p.2 then 1 else 0)) =
      m k l := by
  refine (Fintype.sum_prod_type _).trans ?_
  change ∑ p : K, ∑ q : K, m p q * ((if k = p then (1 : ℝ) else 0) * (if l = q then 1 else 0)) =
    m k l
  rw [Finset.sum_eq_single k (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [ite_eq_right (Ne.symm hp), zero_mul, mul_zero]) fun h ↦ absurd (Finset.mem_univ k) h,
    Finset.sum_eq_single l (fun q _ hq ↦ by rw [ite_eq_right (Ne.symm hq), mul_zero, mul_zero])
      fun h ↦ absurd (Finset.mem_univ l) h,
    ite_eq_left (rfl : k = k), ite_eq_left (rfl : l = l), mul_one, mul_one]

/-- **(1) `response_of_moments`.** EVERY FUNCTION WHOSE MEAN AND WHOSE INTEGRALS AGAINST SINGLE LEGS
    VANISH HAS A RESPONSE: the currents are the sums and differences of two unit vectors, the
    weights are read from its integrals against two legs. -/
theorem response_of_moments [Fintype K] [DecidableEq K] (h0 : ∫ y, Z y ∂ν = 0)
    (h1 : ∀ k, ∫ y, Z y * f k y ∂ν = 0) : Response ν f Z (pairWeight ν f Z) pairVec where
  zero := h0
  one := h1
  two k l := by
    obtain ⟨m, hm⟩ : ∃ m : K → K → ℝ, ∀ p q, m p q = ∫ y, Z y * (f p y * f q y) ∂ν :=
      ⟨_, fun _ _ ↦ rfl⟩
    have hs : ∀ p q, m p q = m q p := fun p q ↦ by
      rw [hm, hm]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        congrArg (Z y * ·) (mul_comm (f p y) (f q y)))
    have e : ∀ p : K × K, ∑ b : Bool, pairWeight ν f Z (p, b) *
        (pairVec (p, b) k * pairVec (p, b) l) =
          1 / 4 * (m p.1 p.2 * ((if k = p.1 then (1 : ℝ) else 0) * (if l = p.2 then 1 else 0))) +
          1 / 4 * (m p.1 p.2 * ((if l = p.1 then (1 : ℝ) else 0) * (if k = p.2 then 1 else 0))) :=
      fun p ↦ by
        rw [Fintype.sum_bool, hm]
        unfold pairWeight pairVec
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
    have e1 : ∑ j, pairWeight ν f Z j * (pairVec j k * pairVec j l) = (m k l + m l k) / 4 := by
      refine (Fintype.sum_prod_type _).trans ((Finset.sum_congr rfl fun p _ ↦ e p).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pick, sum_pick]
      ring
    rw [e1, hs l k, ← hm]
    ring

/-- The integrals of a bounded function against two legs that are at most one where it does not
    vanish exist. -/
theorem integrable_mul_legs [IsFiniteMeasure ν] (hZm : Measurable Z) {b : ℝ}
    (hZb : ∀ y, |Z y| ≤ b) (hf : ∀ k, Measurable (f k)) (hB : ∀ k y, Z y ≠ 0 → |f k y| ≤ 1)
    (k l : K) : Integrable (fun y ↦ Z y * (f k y * f l y)) ν := by
  refine Integrable.of_bound (C := b * (1 * 1))
    (hZm.mul ((hf k).mul (hf l))).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have hb := (abs_nonneg _).trans (hZb y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  by_cases hy : Z y = 0
  · rw [hy, abs_zero, zero_mul]
    exact mul_nonneg hb (mul_nonneg zero_le_one zero_le_one)
  · exact mul_le_mul (hZb y) (mul_le_mul (hB k y hy) (hB l y hy) (abs_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb

variable {J : Type*} [Fintype J] {α : J → ℝ} {c : J → K → ℝ}

/-- **(1) `two_mul_responseSum_eq`.** THE RESPONSE AT TWO FIELDS of the legs is half of the integral
    of the function against the product of the two linear forms. -/
theorem two_mul_responseSum_eq [Fintype K] (H : Response ν f Z α c)
    (hi : ∀ k l, Integrable (fun y ↦ Z y * (f k y * f l y)) ν) (g h : K → ℝ) :
    2 * ∑ j, α j * ((∑ k, g k * c j k) * ∑ k, h k * c j k) =
      ∫ y, Z y * ((∑ k, g k * f k y) * ∑ k, h k * f k y) ∂ν := by
  have e : ∀ y, Z y * ((∑ k, g k * f k y) * ∑ k, h k * f k y) =
      ∑ k, ∑ l, g k * h l * (Z y * (f k y * f l y)) := fun y ↦ by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have e2 : ∀ k, ∫ y, ∑ l, g k * h l * (Z y * (f k y * f l y)) ∂ν =
      ∑ l, g k * h l * (2 * ∑ j, α j * (c j k * c j l)) := fun k ↦ by
    rw [integral_finsetSum _ fun l _ ↦ (hi k l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, H.two]
  have e3 : ∀ j, (∑ k, g k * c j k) * ∑ k, h k * c j k =
      ∑ k, ∑ l, g k * h l * (c j k * c j l) := fun j ↦ by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hi k l).const_mul _]
  simp only [e2, e3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **(1) `abs_responseSum_mixed_le`.** Its size, where the function does not vanish the two linear
    forms being at most `ε₁` and `ε₂`. -/
theorem abs_responseSum_mixed_le [Fintype K] (H : Response ν f Z α c)
    (hi : ∀ k l, Integrable (fun y ↦ Z y * (f k y * f l y)) ν) (hZ : Integrable Z ν)
    (g h : K → ℝ) {ε₁ ε₂ : ℝ} (hg : ∀ y, Z y ≠ 0 → |∑ k, g k * f k y| ≤ ε₁)
    (hh : ∀ y, Z y ≠ 0 → |∑ k, h k * f k y| ≤ ε₂) :
    |∑ j, α j * ((∑ k, g k * c j k) * ∑ k, h k * c j k)| ≤ ε₁ * ε₂ / 2 * ∫ y, |Z y| ∂ν := by
  have k1 : |∫ y, Z y * ((∑ k, g k * f k y) * ∑ k, h k * f k y) ∂ν| ≤
      ε₁ * ε₂ * ∫ y, |Z y| ∂ν := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ abs_nonneg _)
      (hZ.abs.const_mul _) (Filter.Eventually.of_forall fun y ↦ ?_)
    change |Z y * ((∑ k, g k * f k y) * ∑ k, h k * f k y)| ≤ ε₁ * ε₂ * |Z y|
    by_cases hy : Z y = 0
    · rw [hy, zero_mul, abs_zero, mul_zero]
    · rw [abs_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hg y hy) (hh y hy) (abs_nonneg _)
        ((abs_nonneg _).trans (hg y hy))) (abs_nonneg _)
  rw [← two_mul_responseSum_eq H hi, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at k1
  linarith

end Exists

/-! ## Section 2. A map that keeps the measure, the near set and the potential keeps the near law -/

section Keep

variable {Y : Type*} [MeasurableSpace Y]

/-- **(2) `measurePreserving_nearLaw`.** The law of a cluster is kept by every map that keeps its
    measure, its near set and, on the near set, its potential. -/
theorem measurePreserving_nearLaw {q : Measure Y} {N : Set Y} {s : Y → ℝ} {σ : Y → Y}
    (hσ : MeasurePreserving σ q q) (hN : MeasurableSet N) (hs : Measurable s)
    (hσN : σ ⁻¹' N = N) (hσs : ∀ y ∈ N, s (σ y) = s y) :
    MeasurePreserving σ (nearLaw q N s) (nearLaw q N s) := by
  have h1 : MeasurePreserving σ (q.restrict N) (q.restrict N) := by
    have h := hσ.restrict_preimage hN
    rwa [hσN] at h
  refine ⟨hσ.measurable, Measure.ext fun A hA ↦ ?_⟩
  have hme : Measurable fun y ↦ ENNReal.ofReal
      (Real.exp (-s y) / ∫ y, Real.exp (-s y) ∂q.restrict N) :=
    ((Real.measurable_exp.comp hs.neg).div_const _).ennreal_ofReal
  rw [Measure.map_apply hσ.measurable hA]
  unfold nearLaw
  rw [tilted_apply' _ _ (hσ.measurable hA), tilted_apply' _ _ hA]
  refine Eq.trans (lintegral_congr_ae ?_) (h1.setLIntegral_comp_preimage hA hme)
  have h2 : ∀ᵐ y ∂q.restrict N, y ∈ N := ae_restrict_mem hN
  filter_upwards [ae_restrict_of_ae h2] with y hy
  exact congrArg (fun r ↦ ENNReal.ofReal
    (Real.exp (-r) / ∫ y, Real.exp (-s y) ∂q.restrict N)) (hσs y hy).symm

/-- The integral of a function along a map that keeps the measure. -/
theorem integral_comp_of_preserving {ν : Measure Y} {σ : Y → Y} (hσ : MeasurePreserving σ ν ν)
    {F : Y → ℝ} (hF : Measurable F) : ∫ y, F (σ y) ∂ν = ∫ y, F y ∂ν := by
  have h := integral_map (μ := ν) hσ.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [hσ.map_eq] at h
  exact h.symm

/-- **(2) `centredOn`.** A function less its mean, on the near set. -/
def centredOn (ν : Measure Y) (N : Set Y) (g : Y → ℝ) : Y → ℝ :=
  N.indicator fun y ↦ g y - ∫ y, g y ∂ν

theorem centredOn_of_mem {ν : Measure Y} {N : Set Y} (g : Y → ℝ) {y : Y} (hy : y ∈ N) :
    centredOn ν N g y = g y - ∫ y, g y ∂ν := Set.indicator_of_mem hy _

theorem centredOn_of_notMem {ν : Measure Y} {N : Set Y} (g : Y → ℝ) {y : Y} (hy : y ∉ N) :
    centredOn ν N g y = 0 := Set.indicator_of_notMem hy _

/-- **(2) `integral_centredOn`.** Its mean is zero, for a law that lives on the near set. -/
theorem integral_centredOn {ν : Measure Y} [IsProbabilityMeasure ν] {N : Set Y}
    (hN : ∀ᵐ y ∂ν, y ∈ N) {g : Y → ℝ} (hg : Integrable g ν) :
    ∫ y, centredOn ν N g y ∂ν = 0 := by
  have e : ∀ᵐ y ∂ν, centredOn ν N g y = g y - ∫ y, g y ∂ν := hN.mono fun y hy ↦
    centredOn_of_mem g hy
  rw [integral_congr_ae e, integral_sub hg (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self]

/-- The mean of a function that is bounded on the near set, for a law that lives there. -/
theorem abs_integral_le_of_near {ν : Measure Y} [IsProbabilityMeasure ν] {N : Set Y}
    (hN : ∀ᵐ y ∂ν, y ∈ N) {g : Y → ℝ} {b : ℝ} (hb : ∀ y ∈ N, |g y| ≤ b) :
    |∫ y, g y ∂ν| ≤ b := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := b)
    (hN.mono fun y hy ↦ (Real.norm_eq_abs _).trans_le (hb y hy))
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h

theorem abs_centredOn_le {ν : Measure Y} [IsProbabilityMeasure ν] {N : Set Y}
    (hN : ∀ᵐ y ∂ν, y ∈ N) {g : Y → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ y ∈ N, |g y| ≤ b) (y : Y) :
    |centredOn ν N g y| ≤ 2 * b := by
  by_cases hy : y ∈ N
  · rw [centredOn_of_mem g hy]
    have h := abs_integral_le_of_near hN hb
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [hb y hy]
  · rw [centredOn_of_notMem g hy, abs_zero]
    linarith

theorem measurable_centredOn {ν : Measure Y} {N : Set Y} (hN : MeasurableSet N) {g : Y → ℝ}
    (hg : Measurable g) : Measurable (centredOn ν N g) :=
  (hg.sub_const _).indicator hN

/-- A map that keeps the near set and the function keeps the centred function. -/
theorem centredOn_comp {ν : Measure Y} {N : Set Y} {g : Y → ℝ} {σ : Y → Y}
    (hσN : σ ⁻¹' N = N) (hg : ∀ y, g (σ y) = g y) (y : Y) :
    centredOn ν N g (σ y) = centredOn ν N g y := by
  by_cases hy : y ∈ N
  · have h : σ y ∈ N := by
      rw [← hσN] at hy
      exact hy
    rw [centredOn_of_mem g h, centredOn_of_mem g hy, hg]
  · have h : σ y ∉ N := fun h ↦ hy (by
      rw [← hσN]
      exact h)
    rw [centredOn_of_notMem g h, centredOn_of_notMem g hy]

end Keep

/-! ## Section 3. The coordinates of a link under a constant rotation, and the first moments -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(3) `rotMat`.** The matrix of the conjugation with an element of the group in the orthonormal
    basis of the Lie algebra. -/
def rotMat (h : carrierRange L) (β γ : Fin (Module.finrank ℝ 𝔤)) : ℝ :=
  frobInner (canonicalLieBasis L β).1 (h.1.1 * (canonicalLieBasis L γ).1 * h.1.1ᴴ)

/-- **(3) `conj_basis`.** The conjugate of an element of the basis. -/
theorem conj_basis (h : carrierRange L) (γ : Fin (Module.finrank ℝ 𝔤)) :
    h.1.1 * (canonicalLieBasis L γ).1 * h.1.1ᴴ =
      ∑ β, rotMat L h β γ • (canonicalLieBasis L β).1 :=
  span_canonicalLieBasis L ⟨_, lieTangent_ad_mem h.2 (canonicalLieBasis L γ).2⟩

theorem frobNorm_conj (h : carrierRange L) (A : 𝓜) :
    frobNorm (h.1.1 * A * h.1.1ᴴ) = frobNorm A :=
  (frobNorm_unitary_mul_right (h.1.1 * A) h.1⁻¹).trans (frobNorm_unitary_mul_left h.1 A)

/-- **(3) `norm_conj_sub_one`.** A link and its conjugate are at the same distance from the unit. -/
theorem norm_conj_sub_one (h g : carrierRange L) :
    ‖matrixHom L (h * g * h⁻¹) - 1‖ = ‖matrixHom L g - 1‖ := by
  have hu : h.1.1 * h.1.1ᴴ = 1 := unitary_mul_conjTranspose_self h.1
  have e : matrixHom L (h * g * h⁻¹) - 1 = h.1.1 * (matrixHom L g - 1) * h.1.1ᴴ := by
    have e1 : matrixHom L (h * g * h⁻¹) = h.1.1 * matrixHom L g * h.1.1ᴴ := by
      rw [map_mul, map_mul]
      rfl
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
  rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm, e]
  exact frobNorm_conj L h _

variable {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L} {ϑ₀ ϑ : ℝ}

/-- **(3) `co_eq_frobInner`.** A coordinate is the inner product with the logarithm. -/
theorem co_eq_frobInner (β : Fin (Module.finrank ℝ 𝔤)) (g : carrierRange L) :
    co β g = frobInner (canonicalLieBasis L β).1
      (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) :=
  (frobInner_orthonormal_linComb (isFrobOrthonormal_canonicalLieBasis L) β fun γ ↦ co γ g).symm

/-- The exponential of a conjugate. -/
theorem exp_conj_mul {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M] {a b : M}
    (hab : a * b = 1) (hba : b * a = 1) (X : M) :
    NormedSpace.exp (a * X * b) = a * NormedSpace.exp X * b := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  exact NormedSpace.exp_units_conj (⟨a, b, hab, hba⟩ : Mˣ) X

/-- **(3) `linkLog_conj`.** THE LOGARITHM OF A CONJUGATE near the unit is the conjugate of the
    logarithm: two small logarithms of one element are equal. -/
theorem linkLog_conj
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) (h : carrierRange L) {g : carrierRange L}
    (hg : ‖matrixHom L g - 1‖ ≤ ϑ) :
    linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * g * h⁻¹) =
      h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ := by
  have hn := norm_conj_sub_one L h g
  have hg0 := hg.trans hϑ
  have hg1 : ‖matrixHom L (h * g * h⁻¹) - 1‖ ≤ ϑ₀ := hn.le.trans hg0
  have hA : frobNorm (linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * g * h⁻¹)) ≤
      1 / 10 := by
    have k := H.log_le _ hg1
    rw [hn, ringNorm_eq_frobNorm] at k
    linarith
  have hB : frobNorm (h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ) ≤
      1 / 10 := by
    have k := H.log_le _ hg0
    rw [ringNorm_eq_frobNorm] at k
    rw [frobNorm_conj]
    linarith
  have e : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * g * h⁻¹)) =
      NormedSpace.exp
        (h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ) := by
    have l1 : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * g * h⁻¹)) =
        matrixHom L (h * g * h⁻¹) := H.log_eq _ hg1
    have l0 : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) =
        matrixHom L g := H.log_eq _ hg0
    have c0 : NormedSpace.exp
        (h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ) = h.1.1 *
          NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) * h.1.1ᴴ :=
      exp_conj_mul (unitary_mul_conjTranspose_self h.1) (unitary_conjTranspose_mul_self h.1) _
    rw [l1, c0, l0, map_mul, map_mul]
    rfl
  have k : 1 / 2 * frobNorm (linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * g * h⁻¹) -
      h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ) ≤
      frobNorm (NormedSpace.exp
        (linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * g * h⁻¹)) - NormedSpace.exp
          (h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ)) :=
    (exp_biLipschitz_tenth hA hB).1
  rw [e, sub_self, frobNorm_zero] at k
  exact sub_eq_zero.mp (frobNorm_eq_zero.mp (le_antisymm (by linarith) (frobNorm_nonneg _)))

/-- **(3) `co_conj`.** THE COORDINATES OF A CONJUGATE near the unit are the coordinates turned with
    the matrix of the rotation. -/
theorem co_conj (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) (h : carrierRange L) {g : carrierRange L}
    (hg : ‖matrixHom L g - 1‖ ≤ ϑ) (β : Fin (Module.finrank ℝ 𝔤)) :
    co β (h * g * h⁻¹) = ∑ γ, rotMat L h β γ * co γ g := by
  have e : h.1.1 * linkLog (fun β ↦ (canonicalLieBasis L β).1) co g * h.1.1ᴴ =
      ∑ γ, co γ g • (h.1.1 * (canonicalLieBasis L γ).1 * h.1.1ᴴ) := by
    unfold linkLog
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [co_eq_frobInner L (co := co) β (h * g * h⁻¹), linkLog_conj L H hϑ hϑ' h hg, e,
    frobInner_sum_right]
  exact Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _

/-- **(3) `eq_zero_of_rotMat`.** NO VECTOR OF COORDINATES BUT ZERO IS FIXED BY ALL ROTATIONS: the
    inner product with its element of the Lie algebra is a linear form that the conjugations keep,
    and such a form is zero (`adInvariant_linear_eq_zero`). -/
theorem eq_zero_of_rotMat {m : Fin (Module.finrank ℝ (lieTangent (carrierRange L)
    (isClosed_carrierRange L))) → ℝ} (hm : ∀ h β, m β = ∑ γ, rotMat L h β γ * m γ)
    (β : Fin (Module.finrank ℝ 𝔤)) : m β = 0 := by
  obtain ⟨W, hW⟩ : ∃ W : 𝓜, W = ∑ γ, m γ • (canonicalLieBasis L γ).1 := ⟨_, rfl⟩
  have hfix : ∀ h : carrierRange L, h.1.1 * W * h.1.1ᴴ = W := fun h ↦ by
    have e : h.1.1 * W * h.1.1ᴴ =
        ∑ γ, m γ • (h.1.1 * (canonicalLieBasis L γ).1 * h.1.1ᴴ) := by
      rw [hW, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
    have e2 : ∀ γ, m γ • (h.1.1 * (canonicalLieBasis L γ).1 * h.1.1ᴴ) =
        ∑ β, (rotMat L h β γ * m γ) • (canonicalLieBasis L β).1 := fun γ ↦ by
      rw [conj_basis, Finset.smul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, mul_comm]
    refine e.trans ((Finset.sum_congr rfl fun γ _ ↦ e2 γ).trans ?_)
    rw [Finset.sum_comm, hW]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.sum_smul, ← hm h β]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : 𝓜 →ₗ[ℝ] ℝ, ∀ X, Λ X = frobInner W X :=
    ⟨{ toFun := fun X ↦ frobInner W X
       map_add' := fun X Y ↦ frobInner_add_right W X Y
       map_smul' := fun r X ↦ frobInner_smul_right W X r }, fun _ ↦ rfl⟩
  have h0 := adInvariant_linear_eq_zero L Λ (fun h Y _ ↦ by
    rw [hΛ, hΛ]
    exact (congrArg (fun A ↦ frobInner A (h.1.1 * Y * h.1.1ᴴ)) (hfix h).symm).trans
      (frobInner_unitary_conj h.1 W Y)) _ (canonicalLieBasis L β).2
  rw [hΛ, frobInner_symm, hW] at h0
  exact (frobInner_orthonormal_linComb (isFrobOrthonormal_canonicalLieBasis L) β m).symm.trans h0

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- **(3) `integral_mul_co_eq_zero`.** THE FIRST MOMENTS OF A FUNCTION THAT ALL CONSTANT ROTATIONS
    KEEP VANISH: `σ h` turns the link `p` into its conjugate with `h`, keeps the measure and the
    function, and the function vanishes where the link is far from the unit. -/
theorem integral_mul_co_eq_zero
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) {σ : carrierRange L → Y → Y}
    (hσ : ∀ h, MeasurePreserving (σ h) ν ν) {p : Y → carrierRange L} (hp : Measurable p)
    (hpσ : ∀ h y, p (σ h y) = h * p y * h⁻¹) {Z : Y → ℝ} (hZm : Measurable Z)
    (hZ : ∀ h y, Z (σ h y) = Z y) (hZs : ∀ y, Z y ≠ 0 → ‖matrixHom L (p y) - 1‖ ≤ ϑ)
    (hint : ∀ β, Integrable (fun y ↦ Z y * co β (p y)) ν) (β : Fin (Module.finrank ℝ 𝔤)) :
    ∫ y, Z y * co β (p y) ∂ν = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (Module.finrank ℝ 𝔤) → ℝ,
      ∀ β, m β = ∫ y, Z y * co β (p y) ∂ν := ⟨_, fun _ ↦ rfl⟩
  rw [← hm]
  refine eq_zero_of_rotMat L (fun h β ↦ ?_) β
  have e : ∀ y, Z (σ h y) * co β (p (σ h y)) = ∑ γ, rotMat L h β γ * (Z y * co γ (p y)) :=
    fun y ↦ by
      rw [hZ, hpσ]
      by_cases hy : Z y = 0
      · rw [hy, zero_mul]
        exact (Finset.sum_eq_zero fun γ _ ↦ by rw [zero_mul, mul_zero]).symm
      · rw [co_conj L H hϑ hϑ' h (hZs y hy) β, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have k : ∫ y, Z (σ h y) * co β (p (σ h y)) ∂ν = ∫ y, Z y * co β (p y) ∂ν :=
    integral_comp_of_preserving (hσ h) (F := fun y ↦ Z y * co β (p y))
      (hZm.mul ((H.co_meas β).comp hp))
  rw [hm, ← k, integral_congr_ae (Filter.Eventually.of_forall e),
    integral_finsetSum _ fun γ _ ↦ (hint γ).const_mul _]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [integral_const_mul, hm]

/-- **(3) `response_of_kept`.** EVERY BOUNDED FUNCTION OF A FEW LINKS WITH THE MEAN ZERO THAT ALL
    CONSTANT ROTATIONS KEEP HAS A RESPONSE, under every law that they keep. -/
theorem response_of_kept [IsFiniteMeasure ν] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) {σ : carrierRange L → Y → Y}
    (hσ : ∀ h, MeasurePreserving (σ h) ν ν) {p : κ → Y → carrierRange L}
    (hp : ∀ i, Measurable (p i)) (hpσ : ∀ i h y, p i (σ h y) = h * p i y * h⁻¹)
    (dr : κ → Fin (Module.finrank ℝ 𝔤)) {Z : Y → ℝ} (hZm : Measurable Z) {b : ℝ}
    (hZb : ∀ y, |Z y| ≤ b) (hZ : ∀ h y, Z (σ h y) = Z y)
    (hZs : ∀ i y, Z y ≠ 0 → ‖matrixHom L (p i y) - 1‖ ≤ ϑ) (h0 : ∫ y, Z y ∂ν = 0) :
    Response ν (fun i y ↦ co (dr i) (p i y)) Z
      (pairWeight ν (fun i y ↦ co (dr i) (p i y)) Z) pairVec :=
  response_of_moments h0 fun i ↦ integral_mul_co_eq_zero L H hϑ hϑ' hσ (hp i) (hpσ i) hZm hZ
    (hZs i) (fun β ↦ by
      refine Integrable.of_bound (C := b * 1)
        (hZm.mul ((H.co_meas β).comp (hp i))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      have hb := (abs_nonneg _).trans (hZb y)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : Z y = 0
      · rw [hy, abs_zero, zero_mul, mul_one]
        exact hb
      · have k := hZs i y hy
        refine mul_le_mul (hZb y) ((H.co_le β _ (k.trans hϑ)).trans ?_) (abs_nonneg _) hb
        linarith) (dr i)

end Carrier

/-! ## Section 4. The second derivative at the unit field does not see a constant rotation -/

section Rotation

variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] {J₀ I B : Type*} {ρ : G →* M}

/-- **(4) `rotLin`.** The conjugation of the ring with the matrix of an element of the group. -/
def rotLin (ρ : G →* M) (h : G) : M →ₗ[ℝ] M where
  toFun X := ρ h * X * ρ h⁻¹
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' r X := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem rotLin_apply (h : G) (X : M) : rotLin ρ h X = ρ h * X * ρ h⁻¹ := rfl

theorem rho_mul_inv (h : G) : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem rho_inv_mul (h : G) : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem rotLin_mul (h : G) (X Y : M) : rotLin ρ h (X * Y) = rotLin ρ h X * rotLin ρ h Y := by
  rw [rotLin_apply, rotLin_apply, rotLin_apply]
  calc ρ h * (X * Y) * ρ h⁻¹ = ρ h * X * 1 * Y * ρ h⁻¹ := by rw [mul_one, mul_assoc (ρ h) X Y]
    _ = ρ h * X * (ρ h⁻¹ * ρ h) * Y * ρ h⁻¹ := by rw [rho_inv_mul]
    _ = ρ h * X * ρ h⁻¹ * (ρ h * Y * ρ h⁻¹) := by simp only [mul_assoc]

theorem rotLin_inv (h : G) (X : M) : rotLin ρ h (rotLin ρ h⁻¹ X) = X := by
  rw [rotLin_apply, rotLin_apply, inv_inv]
  calc ρ h * (ρ h⁻¹ * X * ρ h) * ρ h⁻¹ = ρ h * ρ h⁻¹ * X * (ρ h * ρ h⁻¹) := by
        simp only [mul_assoc]
    _ = X := by rw [rho_mul_inv, one_mul, mul_one]

/-- **(4) `rotField`.** A field of the group with every link conjugated with one element. -/
def rotField {X : Type*} (h : G) (U : X → G) : X → G := fun e ↦ h * U e * h⁻¹

theorem rotField_apply {X : Type*} (h : G) (U : X → G) (e : X) :
    rotField h U e = h * U e * h⁻¹ := rfl

theorem rho_rotField {X : Type*} (h : G) (U : X → G) (e : X) :
    ρ (rotField h U e) = rotLin ρ h (ρ (U e)) := by
  rw [rotLin_apply]
  change ρ (h * U e * h⁻¹) = _
  rw [map_mul, map_mul]

/-- **(4) `turnDir_pointOf`.** The matrices of a rotated field. -/
theorem turnDir_pointOf (h : G) (V : J₀ → G) (U : I → G) :
    turnDir (rotLin ρ h) (pointOf ρ V U) = pointOf ρ (rotField h V) (rotField h U) :=
  Prod.ext (funext fun ℓ ↦ (rho_rotField h V ℓ).symm) (funext fun e ↦ (rho_rotField h U e).symm)

/-- **(4) `turnLin`.** The turn of a direction is linear. -/
def turnLin (τ : M →ₗ[ℝ] M) : ((J₀ → M) × (I → M)) →ₗ[ℝ] ((J₀ → M) × (I → M)) where
  toFun := turnDir τ
  map_add' X Y := Prod.ext (funext fun ℓ ↦ map_add τ (X.1 ℓ) (Y.1 ℓ))
    (funext fun e ↦ map_add τ (X.2 e) (Y.2 e))
  map_smul' r X := Prod.ext (funext fun ℓ ↦ map_smul τ r (X.1 ℓ))
    (funext fun e ↦ map_smul τ r (X.2 e))

theorem turnDir_sum_smul {κ : Type*} [Fintype κ] (τ : M →ₗ[ℝ] M) (y : κ → ℝ)
    (D : κ → (J₀ → M) × (I → M)) :
    turnDir τ (∑ i, y i • D i) = ∑ i, y i • turnDir τ (D i) := by
  change turnLin τ (∑ i, y i • D i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul (turnLin τ) (y i) (D i)

variable [Fintype J₀] [Fintype I] [CompleteSpace M] {T₀ : Submodule ℝ M} {T : B → M}
  {co : B → G → ℝ} {ex : M → G} {ϑ₀ : ℝ}

theorem rotLin_exp (h : G) (X : M) :
    rotLin ρ h (NormedSpace.exp X) = NormedSpace.exp (rotLin ρ h X) := by
  rw [rotLin_apply, rotLin_apply, exp_conj_mul (rho_mul_inv h) (rho_inv_mul h)]

/-- The turn of a point moved along a direction. -/
theorem turnDir_expMove (h : G) (u X : (J₀ → M) × (I → M)) (t : ℝ) :
    turnDir (rotLin ρ h) (expMove u X t) =
      expMove (turnDir (rotLin ρ h) u) (turnDir (rotLin ρ h) X) t := by
  classical
  refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
  · rw [expMove_fst]
    change rotLin ρ h ((expMove u X t).1 ℓ) =
      rotLin ρ h (u.1 ℓ) * NormedSpace.exp (t • rotLin ρ h (X.1 ℓ))
    rw [expMove_fst, rotLin_mul, rotLin_exp, map_smul]
  · rw [expMove_snd]
    change rotLin ρ h ((expMove u X t).2 e) =
      rotLin ρ h (u.2 e) * NormedSpace.exp (t • rotLin ρ h (X.2 e))
    rw [expMove_snd, rotLin_mul, rotLin_exp, map_smul]

/-- **(4) `expMove_pointOf`.** A field of the group moved along a direction of the Lie algebra is a
    field of the group. -/
theorem expMove_pointOf [Fintype B] (H : LinkChart ρ T₀ T co ex ϑ₀) (V : J₀ → G) (U : I → G)
    {X : (J₀ → M) × (I → M)} (hX : InAlg T₀ X) (t : ℝ) :
    expMove (pointOf ρ V U) X t =
      pointOf ρ (fun ℓ ↦ V ℓ * ex (t • X.1 ℓ)) fun e ↦ U e * ex (t • X.2 e) := by
  classical
  refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
  · rw [expMove_fst]
    change ρ (V ℓ) * NormedSpace.exp (t • X.1 ℓ) = ρ (V ℓ * ex (t • X.1 ℓ))
    rw [map_mul, H.ex_eq (t • X.1 ℓ) (T₀.smul_mem t (hX (Sum.inl ℓ)))]
  · rw [expMove_snd]
    change ρ (U e) * NormedSpace.exp (t • X.2 e) = ρ (U e * ex (t • X.2 e))
    rw [map_mul, H.ex_eq (t • X.2 e) (T₀.smul_mem t (hX (Sum.inr e)))]

/-- **(4) `rightDer_turn`.** THE DERIVATIVE ALONG A TURNED DIRECTION AT A TURNED FIELD of the group
    is the derivative along the direction at the field, for two functions that agree along the turn
    at the fields of the group: the curves of the derivative stay in the group. -/
theorem rightDer_turn [Fintype B] (H : LinkChart ρ T₀ T co ex ϑ₀)
    {F F' : (J₀ → M) × (I → M) → ℝ} (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (h : G)
    (hinv : ∀ V U, F' (turnDir (rotLin ρ h) (pointOf ρ V U)) = F (pointOf ρ V U))
    {X : (J₀ → M) × (I → M)} (hX : InAlg T₀ X) (V : J₀ → G) (U : I → G) :
    rightDer (turnDir (rotLin ρ h) X) F' (turnDir (rotLin ρ h) (pointOf ρ V U)) =
      rightDer X F (pointOf ρ V U) := by
  have k1 := hasDerivAt_rightMove hF' (turnDir (rotLin ρ h) (pointOf ρ V U))
    (turnDir (rotLin ρ h) X) 0
  have k2 := hasDerivAt_rightMove hF (pointOf ρ V U) X 0
  have e : (fun r : ℝ ↦ F' (turnDir (rotLin ρ h) (pointOf ρ V U) *
      NormedSpace.exp (r • turnDir (rotLin ρ h) X))) =
        fun r ↦ F (pointOf ρ V U * NormedSpace.exp (r • X)) := funext fun r ↦ by
    change F' (expMove (turnDir (rotLin ρ h) (pointOf ρ V U)) (turnDir (rotLin ρ h) X) r) =
      F (expMove (pointOf ρ V U) X r)
    rw [← turnDir_expMove, expMove_pointOf H V U hX]
    exact hinv _ _
  rw [e, zero_smul, NormedSpace.exp_zero, mul_one] at k1
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at k2
  exact k1.unique k2

/-- **(4) `unitTurn_rot`.** A CONSTANT ROTATION IS A TURN OF THE DIRECTIONS THAT THE SECOND
    DERIVATIVE DOES NOT SEE, for every smooth potential that the constant rotations of the fields of
    the group keep. -/
theorem unitTurn_rot [Fintype B] (H : LinkChart ρ T₀ T co ex ϑ₀) {P : (J₀ → M) × (I → M) → ℝ}
    (hP : ContDiff ℝ ∞ P) (h : G)
    (hinv : ∀ V U, P (pointOf ρ (rotField h V) (rotField h U)) = P (pointOf ρ V U))
    (hT : ∀ g : G, ∀ X ∈ T₀, rotLin ρ g X ∈ T₀) {R : B → B → ℝ}
    (hR : ∀ β, rotLin ρ h (T β) = ∑ γ, R β γ • T γ) : UnitTurn P T₀ T (rotLin ρ h) R where
  mem := hT h
  onto X hX := ⟨rotLin ρ h⁻¹ X, hT h⁻¹ X hX, rotLin_inv h X⟩
  matrix := hR
  keep X Y hX hY := by
    have hinv' : ∀ V U, P (turnDir (rotLin ρ h) (pointOf ρ V U)) = P (pointOf ρ V U) :=
      fun V U ↦ by rw [turnDir_pointOf, hinv]
    have k := rightDer_turn H (contDiff_rightDer hP Y)
      (contDiff_rightDer hP (turnDir (rotLin ρ h) Y)) h
      (fun V U ↦ rightDer_turn H hP hP h hinv' hY V U) hX 1 1
    have e : pointOf ρ (1 : J₀ → G) (1 : I → G) = 1 :=
      Prod.ext (funext fun _ ↦ map_one ρ) (funext fun _ ↦ map_one ρ)
    have e' : turnDir (rotLin ρ h) (1 : (J₀ → M) × (I → M)) = 1 := by
      have e1 : rotLin ρ h (1 : M) = 1 := by rw [rotLin_apply, mul_one, rho_mul_inv]
      exact Prod.ext (funext fun _ ↦ e1) (funext fun _ ↦ e1)
    rw [e, e'] at k
    exact k

/-- **(4) `form_eq`.** The second derivative along a combination of directions. -/
theorem form_eq {P : (J₀ → M) × (I → M) → ℝ} (hP : ContDiff ℝ ∞ P) {κ : Type*} [Fintype κ]
    (E : κ → (J₀ → M) × (I → M)) (y : κ → ℝ) :
    ∑ i, ∑ j, y i * y j * hess P 1 E i j = rightDers [∑ i, y i • E i, ∑ i, y i • E i] P 1 := by
  have e1 : ∀ D, rightDers [∑ i, y i • E i, D] P 1 = ∑ i, y i * rightDers [E i, D] P 1 :=
    fun D ↦ by
      change (unitBil hP).flip D (∑ i, y i • E i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul ((unitBil hP).flip D) (y i) (E i)).trans rfl
  have e2 : ∀ i, rightDers [E i, ∑ j, y j • E j] P 1 = ∑ j, y j * hess P 1 E i j := fun i ↦ by
    change unitBil hP (E i) (∑ j, y j • E j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_smul (unitBil hP (E i)) (y j) (E j)).trans rfl
  rw [e1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **(4) `form_turn`.** If the combination with the coordinates `y'` is the turn of the combination
    with the coordinates `y`, the form has the same value at both. -/
theorem form_turn {P : (J₀ → M) × (I → M) → ℝ} (hP : ContDiff ℝ ∞ P) {τ : M →ₗ[ℝ] M}
    {R : B → B → ℝ} [Fintype B] (hτ : UnitTurn P T₀ T τ R) {κ : Type*} [Fintype κ]
    {E : κ → (J₀ → M) × (I → M)} (hE : ∀ i, InAlg T₀ (E i)) {y y' : κ → ℝ}
    (h : ∑ i, y' i • E i = turnDir τ (∑ i, y i • E i)) :
    ∑ i, ∑ j, y' i * y' j * hess P 1 E i j = ∑ i, ∑ j, y i * y j * hess P 1 E i j := by
  have hD : InAlg T₀ (∑ i, y i • E i) := fun a ↦ by
    cases a with
    | inl ℓ =>
      change (∑ i, y i • E i).1 ℓ ∈ T₀
      rw [Prod.fst_sum, Finset.sum_apply]
      exact T₀.sum_mem fun i _ ↦ T₀.smul_mem (y i) (hE i (Sum.inl ℓ))
    | inr e =>
      change (∑ i, y i • E i).2 e ∈ T₀
      rw [Prod.snd_sum, Finset.sum_apply]
      exact T₀.sum_mem fun i _ ↦ T₀.smul_mem (y i) (hE i (Sum.inr e))
  rw [form_eq hP, form_eq hP, h]
  exact hτ.keep _ _ hD hD

end Rotation

/-! ## Section 5. The functions of a few sets of links that all constant rotations keep -/

section Sets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(5) `measurePreserving_rotField`.** A constant rotation keeps the product of the Haar
    measures. -/
theorem measurePreserving_rotField {X : Type*} [Fintype X] (h : carrierRange L) :
    MeasurePreserving (rotField h : (X → carrierRange L) → X → carrierRange L)
      (Measure.pi fun _ : X ↦ probHaar (carrierRange L))
      (Measure.pi fun _ : X ↦ probHaar (carrierRange L)) :=
  measurePreserving_pi (f := fun (_ : X) (g : carrierRange L) ↦ h * g * h⁻¹) _ _ fun _ ↦
    (measurePreserving_mul_right (probHaar (carrierRange L)) h⁻¹).comp
      (measurePreserving_mul_left (probHaar (carrierRange L)) h)

/-- **(5) `mem_nearOn_rotField`.** It keeps the near fields. -/
theorem mem_nearOn_rotField {X : Type*} (h : carrierRange L) (U : X → carrierRange L) (ϑ : ℝ) :
    rotField h U ∈ nearOn (matrixHom L) ϑ (Set.univ : Set X) ↔
      U ∈ nearOn (matrixHom L) ϑ (Set.univ : Set X) :=
  ⟨fun k e he ↦ (norm_conj_sub_one L h (U e)).symm.le.trans (k e he),
    fun k e he ↦ (norm_conj_sub_one L h (U e)).le.trans (k e he)⟩

/-- **(5) `setsNear`.** The near fields of a few sets of links. -/
def setsNear (A₀ C : Type*) (ϑ : ℝ) : Set (A₀ → C → carrierRange L) :=
  Set.univ.pi fun _ : A₀ ↦ nearOn (matrixHom L) ϑ (Set.univ : Set C)

theorem preimage_setsNear {A₀ C : Type*} (h : carrierRange L) (ϑ : ℝ) :
    (fun (x : A₀ → C → carrierRange L) (a : A₀) ↦ rotField h (x a)) ⁻¹' setsNear L A₀ C ϑ =
      setsNear L A₀ C ϑ :=
  Set.ext fun x ↦ ⟨fun k a ha ↦ (mem_nearOn_rotField L h (x a) ϑ).mp (k a ha),
    fun k a ha ↦ (mem_nearOn_rotField L h (x a) ϑ).mpr (k a ha)⟩

variable {A₀ C I J₀ : Type*} [Fintype A₀] [Fintype C] [Fintype I] [Fintype J₀]
  {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L} {ϑ₀ ϑ : ℝ}
  {P : (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}

/-- **(5) `TurnsWith`.** A family of directions, one for every coordinate of the links of a few
    sets, that turns as its coordinates do under every constant rotation. -/
def TurnsWith (E : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜)) : Prop :=
  ∀ (h : carrierRange L) (a : A₀) (k : C) (γ : Fin (Module.finrank ℝ 𝔤)),
    turnDir (rotLin (matrixHom L) h) (E (a, (k, γ))) = ∑ β, rotMat L h β γ • E (a, (k, β))

/-- **(5) `RotFrame`.** A POTENTIAL OF LINK FIELDS THAT ALL CONSTANT ROTATIONS KEEP, WITH A FAMILY
    OF DIRECTIONS THAT TURNS WITH THEM, and a radius within the chart of the logarithm. -/
structure RotFrame (P : (J₀ → 𝓜) × (I → 𝓜) → ℝ)
    (E : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜))
    (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (ex : 𝓜 → carrierRange L) (ϑ₀ ϑ : ℝ) :
    Prop where
  /-- the logarithm near the unit -/
  chart : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀
  /-- the radius is positive -/
  pos : 0 < ϑ
  /-- it lies in the chart -/
  le_chart : ϑ ≤ ϑ₀
  /-- it is small -/
  le_small : ϑ ≤ 1 / 20
  /-- the potential is smooth -/
  smooth : ContDiff ℝ ∞ P
  /-- the constant rotations keep it at the fields of the group -/
  kept : ∀ (h : carrierRange L) (V : J₀ → carrierRange L) (U : I → carrierRange L),
    P (pointOf (matrixHom L) (rotField h V) (rotField h U)) = P (pointOf (matrixHom L) V U)
  /-- the values of the directions -/
  mem : ∀ i, InAlg 𝔤 (E i)
  /-- the directions turn -/
  turn : TurnsWith L E

/-- **(5) `unitTurn_carrier`.** The constant rotations are turns that the second derivative does not
    see. -/
theorem unitTurn_carrier
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hP : ContDiff ℝ ∞ P) (h : carrierRange L)
    (hinv : ∀ V U, P (pointOf (matrixHom L) (rotField h V) (rotField h U)) =
      P (pointOf (matrixHom L) V U)) :
    UnitTurn P 𝔤 (fun β ↦ (canonicalLieBasis L β).1) (rotLin (matrixHom L) h)
      fun β γ ↦ rotMat L h γ β :=
  unitTurn_rot H hP h hinv (fun g _ hX ↦ lieTangent_ad_mem g.2 hX) fun β ↦ conj_basis L h β

/-- **(5) `turnsWith_of_lifts`.** THE LIFTS OF A FEW SETS OF LINKS TURN WITH THE CONSTANT ROTATIONS:
    the clause of `UnitForm.exists_setLifts` on the turns, for a potential that they keep. -/
theorem turnsWith_of_lifts
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hP : ContDiff ℝ ∞ P)
    (hinv : ∀ h V U, P (pointOf (matrixHom L) (rotField h V) (rotField h U)) =
      P (pointOf (matrixHom L) V U))
    {E : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜)} (hE0 : ∀ i, (E i).1 = 0)
    (hE : ∀ (τ : 𝓜 →ₗ[ℝ] 𝓜) (R : Fin (Module.finrank ℝ 𝔤) → Fin (Module.finrank ℝ 𝔤) → ℝ),
      UnitTurn P 𝔤 (fun β ↦ (canonicalLieBasis L β).1) τ R → ∀ a k β e,
        τ ((E (a, (k, β))).2 e) = ∑ γ, R β γ • (E (a, (k, γ))).2 e) : TurnsWith L E := by
  intro h a k γ
  refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
  · rw [Prod.fst_sum, Finset.sum_apply]
    have e1 : (turnDir (rotLin (matrixHom L) h) (E (a, (k, γ)))).1 ℓ = 0 := by
      change rotLin (matrixHom L) h ((E (a, (k, γ))).1 ℓ) = 0
      rw [hE0]
      exact map_zero _
    refine e1.trans (Finset.sum_eq_zero fun β _ ↦ ?_).symm
    change rotMat L h β γ • (E (a, (k, β))).1 ℓ = 0
    rw [hE0]
    exact smul_zero _
  · rw [Prod.snd_sum, Finset.sum_apply]
    exact hE _ _ (unitTurn_carrier L H hP h (hinv h)) a k γ e

/-- **(5) `sum_co_turn`.** The combination of a turning family with the coordinates of a conjugate
    is the turn of the combination with the coordinates of the link. -/
theorem sum_co_turn (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) (h : carrierRange L) {g : carrierRange L}
    (hg : ‖matrixHom L g - 1‖ ≤ ϑ) {D : Fin (Module.finrank ℝ 𝔤) → (J₀ → 𝓜) × (I → 𝓜)}
    (hD : ∀ γ, turnDir (rotLin (matrixHom L) h) (D γ) = ∑ β, rotMat L h β γ • D β) :
    ∑ β, co β (h * g * h⁻¹) • D β =
      turnDir (rotLin (matrixHom L) h) (∑ γ, co γ g • D γ) := by
  rw [turnDir_sum_smul]
  have e1 : ∀ β, co β (h * g * h⁻¹) • D β = ∑ γ, (rotMat L h β γ * co γ g) • D β := fun β ↦ by
    rw [co_conj L H hϑ hϑ' h hg β, Finset.sum_smul]
  have e2 : ∀ γ, co γ g • turnDir (rotLin (matrixHom L) h) (D γ) =
      ∑ β, (rotMat L h β γ * co γ g) • D β := fun γ ↦ by
    rw [hD, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, mul_comm]
  exact (Finset.sum_congr rfl fun β _ ↦ e1 β).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun γ _ ↦ (e2 γ).symm))

/-- **(5) `sum_pairs_turn`.** The same for the links of a set. -/
theorem sum_pairs_turn
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) (h : carrierRange L) {u : C → carrierRange L}
    (hu : ∀ k, ‖matrixHom L (u k) - 1‖ ≤ ϑ)
    {D : C × Fin (Module.finrank ℝ 𝔤) → (J₀ → 𝓜) × (I → 𝓜)}
    (hD : ∀ k γ, turnDir (rotLin (matrixHom L) h) (D (k, γ)) =
      ∑ β, rotMat L h β γ • D (k, β)) :
    ∑ i : C × Fin (Module.finrank ℝ 𝔤), co i.2 (h * u i.1 * h⁻¹) • D i =
      turnDir (rotLin (matrixHom L) h)
        (∑ i : C × Fin (Module.finrank ℝ 𝔤), co i.2 (u i.1) • D i) := by
  have s1 : ∑ i : C × Fin (Module.finrank ℝ 𝔤), co i.2 (h * u i.1 * h⁻¹) • D i =
      ∑ k, ∑ β, co β (h * u k * h⁻¹) • D (k, β) := Fintype.sum_prod_type _
  have s2 : ∑ i : C × Fin (Module.finrank ℝ 𝔤), co i.2 (u i.1) • D i =
      ∑ k, ∑ β, co β (u k) • D (k, β) := Fintype.sum_prod_type _
  rw [s1, s2]
  refine (Finset.sum_congr rfl fun k _ ↦ sum_co_turn L H hϑ hϑ' h (hu k) (hD k)).trans ?_
  exact (map_sum (turnLin (rotLin (matrixHom L) h)) (fun k ↦ ∑ β, co β (u k) • D (k, β))
    Finset.univ).symm

variable {E : A₀ × (C × Fin (Module.finrank ℝ (lieTangent (carrierRange L)
    (isClosed_carrierRange L)))) → (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
      (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}

/-- **(5) `selfPot_rot`.** THE FORM OF THE SETS IS KEPT by the constant rotations of their near
    fields. -/
theorem selfPot_rot (H : RotFrame L P E co ex ϑ₀ ϑ) (h : carrierRange L)
    {x : A₀ → C → carrierRange L} (hx : ∀ a k, ‖matrixHom L (x a k) - 1‖ ≤ ϑ) :
    selfPot (hess P 1 E) (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
        (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1)) (fun a ↦ rotField h (x a)) =
      selfPot (hess P 1 E) (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
        (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1)) x := by
  have s1 : ∑ i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)),
      co i.2.2 (h * x i.1 i.2.1 * h⁻¹) • E i =
        ∑ a, ∑ k : C × Fin (Module.finrank ℝ 𝔤), co k.2 (h * x a k.1 * h⁻¹) • E (a, k) :=
    Fintype.sum_prod_type _
  have s2 : ∑ i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)), co i.2.2 (x i.1 i.2.1) • E i =
      ∑ a, ∑ k : C × Fin (Module.finrank ℝ 𝔤), co k.2 (x a k.1) • E (a, k) :=
    Fintype.sum_prod_type _
  have hs : ∑ i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)), co i.2.2 (h * x i.1 i.2.1 * h⁻¹) • E i =
      turnDir (rotLin (matrixHom L) h)
        (∑ i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)), co i.2.2 (x i.1 i.2.1) • E i) := by
    rw [s1, s2]
    refine (Finset.sum_congr rfl fun a _ ↦ sum_pairs_turn L H.chart H.le_chart H.le_small h
      (hx a) (D := fun k ↦ E (a, k)) (H.turn h a)).trans ?_
    exact (map_sum (turnLin (rotLin (matrixHom L) h))
      (fun a ↦ ∑ k : C × Fin (Module.finrank ℝ 𝔤), co k.2 (x a k.1) • E (a, k))
      Finset.univ).symm
  unfold selfPot
  exact congrArg (· / 2) (form_turn H.smooth
    (unitTurn_carrier L H.chart H.smooth h (H.kept h)) H.mem
    (y := fun i ↦ co i.2.2 (x i.1 i.2.1)) (y' := fun i ↦ co i.2.2 (h * x i.1 i.2.1 * h⁻¹)) hs)

/-- **(5) `setsLaw`.** The law of a few sets of links alone: the Haar measures on the near fields
    with the form of the sets. -/
def setsLaw (P : (J₀ → 𝓜) × (I → 𝓜) → ℝ)
    (E : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜))
    (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (ϑ : ℝ) :
    Measure (A₀ → C → carrierRange L) :=
  nearLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
    (Set.univ.pi fun _ : A₀ ↦ nearOn (matrixHom L) ϑ (Set.univ : Set C))
    (selfPot (hess P 1 E) fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
      (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1))

theorem measurable_legs (H : RotFrame L P E co ex ϑ₀ ϑ)
    (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) :
    Measurable fun x : A₀ → C → carrierRange L ↦ co i.2.2 (x i.1 i.2.1) :=
  (H.chart.co_meas i.2.2).comp
    ((measurable_pi_apply i.2.1).comp (measurable_pi_apply i.1))

theorem measurable_selfPot (H : RotFrame L P E co ex ϑ₀ ϑ) :
    Measurable (selfPot (hess P 1 E) fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
      (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1)) := by
  unfold selfPot
  exact (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_legs L H i).mul (measurable_legs L H j)).mul_const _).div_const _

theorem measurableSet_setsNear (ϑ : ℝ) : MeasurableSet (setsNear L A₀ C ϑ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_nearOn (unitaryHom_matrixHom L).cont _ _

/-- A coordinate of a near field is at most one. -/
theorem abs_leg_le (H : RotFrame L P E co ex ϑ₀ ϑ) {x : A₀ → C → carrierRange L}
    (hx : x ∈ setsNear L A₀ C ϑ) (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) :
    |co i.2.2 (x i.1 i.2.1)| ≤ 1 := by
  have k : ‖matrixHom L (x i.1 i.2.1) - 1‖ ≤ ϑ := hx i.1 (Set.mem_univ _) i.2.1 (Set.mem_univ _)
  refine (H.chart.co_le i.2.2 _ (k.trans H.le_chart)).trans ?_
  have := H.le_small
  linarith

theorem isProbabilityMeasure_setsLaw (H : RotFrame L P E co ex ϑ₀ ϑ) :
    IsProbabilityMeasure (setsLaw L P E co ϑ) := by
  have h0 : (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (Set.univ.pi fun _ : A₀ ↦ nearOn (matrixHom L) ϑ (Set.univ : Set C)) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      nearOn_ne_zero (unitaryHom_matrixHom L).cont H.pos _
  exact isProbabilityMeasure_nearLaw h0 (integrableOn_exp_neg (measurableSet_setsNear L ϑ)
    (measurable_selfPot L H) fun x hx ↦ abs_selfPot_le (hess P 1 E) fun i ↦ abs_leg_le L H hx i)

/-- **(5) `measurePreserving_setsLaw`.** THE CONSTANT ROTATIONS KEEP THE LAW OF THE SETS. -/
theorem measurePreserving_setsLaw (H : RotFrame L P E co ex ϑ₀ ϑ) (h : carrierRange L) :
    MeasurePreserving (fun (x : A₀ → C → carrierRange L) (a : A₀) ↦ rotField h (x a))
      (setsLaw L P E co ϑ) (setsLaw L P E co ϑ) :=
  measurePreserving_nearLaw
    (measurePreserving_pi (f := fun _ : A₀ ↦ (rotField h : (C → carrierRange L) → _)) _ _
      fun _ ↦ measurePreserving_rotField L h)
    (measurableSet_setsNear L ϑ) (measurable_selfPot L H) (preimage_setsNear L h ϑ)
    fun _ hx ↦ selfPot_rot L H h fun a k ↦ hx a (Set.mem_univ _) k (Set.mem_univ _)

theorem setsLaw_ae : ∀ᵐ x ∂setsLaw L P E co ϑ, x ∈ setsNear L A₀ C ϑ :=
  nearLaw_ae (measurableSet_setsNear L ϑ)

variable [DecidableEq A₀] [DecidableEq C]

/-- The response of a function of a few sets of links, from the five facts that it reads. -/
theorem response_sets_of (H : RotFrame L P E co ex ϑ₀ ϑ) {ν : Measure (A₀ → C → carrierRange L)}
    [IsFiniteMeasure ν] (hσ : ∀ h : carrierRange L, MeasurePreserving
      (fun (x : A₀ → C → carrierRange L) (a : A₀) ↦ rotField h (x a)) ν ν)
    {Z : (A₀ → C → carrierRange L) → ℝ} (hZm : Measurable Z) {b : ℝ} (hZb : ∀ x, |Z x| ≤ b)
    (hZ : ∀ (h : carrierRange L) (x : A₀ → C → carrierRange L),
      Z (fun a ↦ rotField h (x a)) = Z x)
    (hZs : ∀ x, Z x ≠ 0 → x ∈ setsNear L A₀ C ϑ) (h0 : ∫ x, Z x ∂ν = 0) :
    Response ν (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) (x : A₀ → C → carrierRange L) ↦
        co i.2.2 (x i.1 i.2.1)) Z
      (pairWeight ν (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
        (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1)) Z) pairVec :=
  response_of_kept L H.chart H.le_chart H.le_small
    (σ := fun h (x : A₀ → C → carrierRange L) (a : A₀) ↦ rotField h (x a)) hσ
    (p := fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) (x : A₀ → C → carrierRange L) ↦
      x i.1 i.2.1)
    (fun i ↦ (measurable_pi_apply i.2.1).comp (measurable_pi_apply i.1))
    (fun i h x ↦ rotField_apply h (x i.1) i.2.1) (fun i ↦ i.2.2) hZm hZb hZ
    (fun i x hx ↦ hZs x hx i.1 (Set.mem_univ _) i.2.1 (Set.mem_univ _)) h0

/-- **(5) `response_sets`.** EVERY MEASURABLE FUNCTION OF A FEW SETS OF LINKS, bounded at the near
    fields, THAT ALL CONSTANT ROTATIONS KEEP HAS, less its mean and cut off to the near fields, A
    RESPONSE under the law of the sets. -/
theorem response_sets (H : RotFrame L P E co ex ϑ₀ ϑ) {g : (A₀ → C → carrierRange L) → ℝ}
    (hg : Measurable g) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ x ∈ setsNear L A₀ C ϑ, |g x| ≤ b)
    (hgk : ∀ (h : carrierRange L) x, g (fun a ↦ rotField h (x a)) = g x) :
    Response (setsLaw L P E co ϑ) (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
        (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1))
      (centredOn (setsLaw L P E co ϑ) (setsNear L A₀ C ϑ) g)
      (pairWeight (setsLaw L P E co ϑ) (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
        (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1))
        (centredOn (setsLaw L P E co ϑ) (setsNear L A₀ C ϑ) g)) pairVec := by
  have h1 := isProbabilityMeasure_setsLaw L H
  have h2 := setsLaw_ae (E := E) (P := P) (co := co) (ϑ := ϑ) L
  have h3 := measurePreserving_setsLaw L H
  have h4 := measurable_centredOn (ν := setsLaw L P E co ϑ) (measurableSet_setsNear L ϑ) hg
  have h5 := abs_centredOn_le h2 hb0 hb
  have h6 := fun h ↦ centredOn_comp (ν := setsLaw L P E co ϑ) (preimage_setsNear L h ϑ) (hgk h)
  have h7 : ∀ x, centredOn (setsLaw L P E co ϑ) (setsNear L A₀ C ϑ) g x ≠ 0 →
      x ∈ setsNear L A₀ C ϑ := fun x hx ↦ by
    by_contra k
    exact hx (centredOn_of_notMem g k)
  have h8 := integral_centredOn h2 (Integrable.of_bound (C := b) hg.aestronglyMeasurable
    (h2.mono fun x hx ↦ (Real.norm_eq_abs _).trans_le (hb x hx)))
  revert h1 h3 h4 h5 h6 h7 h8
  generalize centredOn (setsLaw L P E co ϑ) (setsNear L A₀ C ϑ) g = Z
  generalize setsLaw L P E co ϑ = ν
  intro h1 h3 h4 h5 h6 h7 h8
  exact response_sets_of L H h3 h4 h5 h6 h7 h8

/-- **(5) `responseSum_sets_eq`.** ITS VALUE AT A FIELD `h` OF THE LEGS: half of the integral of the
    centred function against the square of the linear form. -/
theorem responseSum_sets_eq (H : RotFrame L P E co ex ϑ₀ ϑ) {g : (A₀ → C → carrierRange L) → ℝ}
    (hg : Measurable g) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ x ∈ setsNear L A₀ C ϑ, |g x| ≤ b)
    (hgk : ∀ (h : carrierRange L) x, g (fun a ↦ rotField h (x a)) = g x)
    (s t : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ) :
    2 * ∑ j, pairWeight (setsLaw L P E co ϑ) (fun (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)))
        (x : A₀ → C → carrierRange L) ↦ co i.2.2 (x i.1 i.2.1))
        (centredOn (setsLaw L P E co ϑ) (setsNear L A₀ C ϑ) g) j *
          ((∑ i, s i * pairVec j i) * ∑ i, t i * pairVec j i) =
      ∫ x, centredOn (setsLaw L P E co ϑ) (setsNear L A₀ C ϑ) g x *
        ((∑ i, s i * co i.2.2 (x i.1 i.2.1)) * ∑ i, t i * co i.2.2 (x i.1 i.2.1))
          ∂setsLaw L P E co ϑ := by
  have := isProbabilityMeasure_setsLaw L H
  have hae := setsLaw_ae (E := E) (P := P) (co := co) (ϑ := ϑ) L
  exact two_mul_responseSum_eq (response_sets L H hg hb0 hb hgk)
    (integrable_mul_legs (measurable_centredOn (measurableSet_setsNear L ϑ) hg)
      (abs_centredOn_le hae hb0 hb) (measurable_legs L H) fun i x hx ↦ by
        refine abs_leg_le L H ?_ i
        by_contra k
        exact hx (centredOn_of_notMem g k)) s t

end Sets

/-! ## Section 6. The same for one set among four -/

section One

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

variable {C I J₀ : Type*} [Fintype C] [Fintype I] [Fintype J₀]
  {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L} {ϑ₀ ϑ : ℝ}
  {P : (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {E : Fin 4 × (C × Fin (Module.finrank ℝ (lieTangent (carrierRange L)
    (isClosed_carrierRange L)))) → (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
      (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}

/-- **(6) `selfForm_rot`.** THE FORM OF ONE SET IS KEPT by the constant rotations of its near
    fields. -/
theorem selfForm_rot (H : RotFrame L P E co ex ϑ₀ ϑ) (h : carrierRange L) (i : Fin 4)
    {u : C → carrierRange L} (hu : ∀ k, ‖matrixHom L (u k) - 1‖ ≤ ϑ) :
    selfForm (hess P 1 E) i (fun k ↦ co k.2 (rotField h u k.1)) =
      selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1) := by
  have e : ∀ y : C × Fin (Module.finrank ℝ 𝔤) → ℝ, selfForm (hess P 1 E) i y =
      (∑ k, ∑ l, y k * y l * hess P 1 (fun k ↦ E (i, k)) k l) / 2 := fun y ↦ by
    unfold selfForm pairForm
    refine congrArg (· / 2) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
    change hess P 1 E (i, k) (i, l) * y k * y l = y k * y l * hess P 1 E (i, k) (i, l)
    ring
  rw [e, e]
  exact congrArg (· / 2) (form_turn H.smooth
    (unitTurn_carrier L H.chart H.smooth h (H.kept h)) (fun k ↦ H.mem (i, k))
    (y := fun k ↦ co k.2 (u k.1)) (y' := fun k ↦ co k.2 (h * u k.1 * h⁻¹))
    (sum_pairs_turn L H.chart H.le_chart H.le_small h hu (D := fun k ↦ E (i, k)) (H.turn h i)))

/-- **(6) `oneLaw`.** The law of one set of links alone. -/
def oneLaw (P : (J₀ → 𝓜) × (I → 𝓜) → ℝ)
    (E : Fin 4 × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜))
    (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (ϑ : ℝ) (i : Fin 4) :
    Measure (C → carrierRange L) :=
  nearLaw (Measure.pi fun _ : C ↦ probHaar (carrierRange L))
    (nearOn (matrixHom L) ϑ (Set.univ : Set C))
    fun u ↦ selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1)

theorem measurable_leg (H : RotFrame L P E co ex ϑ₀ ϑ) (k : C × Fin (Module.finrank ℝ 𝔤)) :
    Measurable fun u : C → carrierRange L ↦ co k.2 (u k.1) :=
  (H.chart.co_meas k.2).comp (measurable_pi_apply k.1)

theorem measurable_selfForm (H : RotFrame L P E co ex ϑ₀ ϑ) (i : Fin 4) :
    Measurable fun u : C → carrierRange L ↦
      selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1) := by
  unfold selfForm pairForm
  exact (Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
    ((measurable_leg L H k).const_mul _).mul (measurable_leg L H l)).div_const _

theorem abs_one_leg_le (H : RotFrame L P E co ex ϑ₀ ϑ) {u : C → carrierRange L}
    (hu : u ∈ nearOn (matrixHom L) ϑ (Set.univ : Set C))
    (k : C × Fin (Module.finrank ℝ 𝔤)) : |co k.2 (u k.1)| ≤ 1 := by
  have h := hu k.1 (Set.mem_univ _)
  refine (H.chart.co_le k.2 _ (h.trans H.le_chart)).trans ?_
  have := H.le_small
  linarith

theorem isProbabilityMeasure_oneLaw (H : RotFrame L P E co ex ϑ₀ ϑ) (i : Fin 4) :
    IsProbabilityMeasure (oneLaw L P E co ϑ i) :=
  isProbabilityMeasure_nearLaw (nearOn_ne_zero (unitaryHom_matrixHom L).cont H.pos _)
    (integrableOn_exp_neg (measurableSet_nearOn (unitaryHom_matrixHom L).cont _ _)
      (measurable_selfForm L H i) fun _ hu ↦ abs_selfForm_le (hess P 1 E) i fun k ↦
        abs_one_leg_le L H hu k)

/-- **(6) `measurePreserving_oneLaw`.** THE CONSTANT ROTATIONS KEEP THE LAW OF ONE SET. -/
theorem measurePreserving_oneLaw (H : RotFrame L P E co ex ϑ₀ ϑ) (h : carrierRange L)
    (i : Fin 4) : MeasurePreserving (rotField h : (C → carrierRange L) → C → carrierRange L)
      (oneLaw L P E co ϑ i) (oneLaw L P E co ϑ i) :=
  measurePreserving_nearLaw (measurePreserving_rotField L h)
    (measurableSet_nearOn (unitaryHom_matrixHom L).cont _ _) (measurable_selfForm L H i)
    (Set.ext fun u ↦ mem_nearOn_rotField L h u ϑ)
    fun _ hu ↦ selfForm_rot L H h i fun k ↦ hu k (Set.mem_univ _)

theorem oneLaw_ae (i : Fin 4) :
    ∀ᵐ u ∂oneLaw L P E co ϑ i, u ∈ nearOn (matrixHom L) ϑ (Set.univ : Set C) :=
  nearLaw_ae (measurableSet_nearOn (unitaryHom_matrixHom L).cont _ _)

variable [DecidableEq C]

/-- The response of a function of one set of links, from the five facts that it reads. -/
theorem response_one_of (H : RotFrame L P E co ex ϑ₀ ϑ) {ν : Measure (C → carrierRange L)}
    [IsFiniteMeasure ν] (hσ : ∀ h : carrierRange L, MeasurePreserving
      (rotField h : (C → carrierRange L) → C → carrierRange L) ν ν)
    {Z : (C → carrierRange L) → ℝ} (hZm : Measurable Z) {b : ℝ} (hZb : ∀ u, |Z u| ≤ b)
    (hZ : ∀ (h : carrierRange L) (u : C → carrierRange L), Z (rotField h u) = Z u)
    (hZs : ∀ u, Z u ≠ 0 → u ∈ nearOn (matrixHom L) ϑ (Set.univ : Set C))
    (h0 : ∫ u, Z u ∂ν = 0) :
    Response ν (fun (k : C × Fin (Module.finrank ℝ 𝔤)) (u : C → carrierRange L) ↦
        co k.2 (u k.1)) Z
      (pairWeight ν (fun (k : C × Fin (Module.finrank ℝ 𝔤)) (u : C → carrierRange L) ↦
        co k.2 (u k.1)) Z) pairVec :=
  response_of_kept L H.chart H.le_chart H.le_small
    (σ := fun h (u : C → carrierRange L) ↦ rotField h u) hσ
    (p := fun (k : C × Fin (Module.finrank ℝ 𝔤)) (u : C → carrierRange L) ↦ u k.1)
    (fun k ↦ measurable_pi_apply k.1) (fun k h u ↦ rotField_apply h u k.1) (fun k ↦ k.2)
    hZm hZb hZ (fun k u hu ↦ hZs u hu k.1 (Set.mem_univ _)) h0

/-- **(6) `response_one`.** EVERY MEASURABLE FUNCTION OF ONE SET OF LINKS, bounded at the near
    fields, THAT ALL CONSTANT ROTATIONS KEEP HAS, less its mean and cut off to the near fields, A
    RESPONSE under the law of the set. -/
theorem response_one (H : RotFrame L P E co ex ϑ₀ ϑ) (i : Fin 4)
    {g : (C → carrierRange L) → ℝ} (hg : Measurable g) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ u ∈ nearOn (matrixHom L) ϑ (Set.univ : Set C), |g u| ≤ b)
    (hgk : ∀ (h : carrierRange L) u, g (rotField h u) = g u) :
    Response (oneLaw L P E co ϑ i) (fun (k : C × Fin (Module.finrank ℝ 𝔤))
        (u : C → carrierRange L) ↦ co k.2 (u k.1))
      (centredOn (oneLaw L P E co ϑ i) (nearOn (matrixHom L) ϑ (Set.univ : Set C)) g)
      (pairWeight (oneLaw L P E co ϑ i) (fun (k : C × Fin (Module.finrank ℝ 𝔤))
        (u : C → carrierRange L) ↦ co k.2 (u k.1))
        (centredOn (oneLaw L P E co ϑ i) (nearOn (matrixHom L) ϑ (Set.univ : Set C)) g))
      pairVec := by
  have h1 := isProbabilityMeasure_oneLaw L H i
  have h2 := oneLaw_ae (E := E) (P := P) (co := co) (ϑ := ϑ) L i
  have hm := measurableSet_nearOn (J := C) (unitaryHom_matrixHom L).cont ϑ Set.univ
  have h3 := fun h : carrierRange L ↦ measurePreserving_oneLaw L H h i
  have h4 := measurable_centredOn (ν := oneLaw L P E co ϑ i) hm hg
  have h5 := abs_centredOn_le h2 hb0 hb
  have h6' : ∀ h : carrierRange L, (rotField h) ⁻¹' nearOn (matrixHom L) ϑ (Set.univ : Set C) =
      nearOn (matrixHom L) ϑ (Set.univ : Set C) := fun h ↦
    Set.ext fun u ↦ mem_nearOn_rotField L h u ϑ
  have h6 := fun h : carrierRange L ↦ centredOn_comp (ν := oneLaw L P E co ϑ i) (h6' h) (hgk h)
  have h7 : ∀ u, centredOn (oneLaw L P E co ϑ i) (nearOn (matrixHom L) ϑ (Set.univ : Set C)) g u
      ≠ 0 → u ∈ nearOn (matrixHom L) ϑ (Set.univ : Set C) := fun u hu ↦ by
    by_contra k
    exact hu (centredOn_of_notMem g k)
  have h8 := integral_centredOn h2 (Integrable.of_bound (C := b) hg.aestronglyMeasurable
    (h2.mono fun u hu ↦ (Real.norm_eq_abs _).trans_le (hb u hu)))
  revert h1 h3 h4 h5 h6 h7 h8
  generalize centredOn (oneLaw L P E co ϑ i) (nearOn (matrixHom L) ϑ (Set.univ : Set C)) g = Z
  generalize oneLaw L P E co ϑ i = ν
  intro h1 h3 h4 h5 h6 h7 h8
  exact response_one_of L H h3 h4 h5 h6 h7 h8

/-- **(6) `responseSum_one_eq`.** Its value at two fields of the legs. -/
theorem responseSum_one_eq (H : RotFrame L P E co ex ϑ₀ ϑ) (i : Fin 4)
    {g : (C → carrierRange L) → ℝ} (hg : Measurable g) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ u ∈ nearOn (matrixHom L) ϑ (Set.univ : Set C), |g u| ≤ b)
    (hgk : ∀ (h : carrierRange L) u, g (rotField h u) = g u)
    (s t : C × Fin (Module.finrank ℝ 𝔤) → ℝ) :
    2 * ∑ j, pairWeight (oneLaw L P E co ϑ i) (fun (k : C × Fin (Module.finrank ℝ 𝔤))
        (u : C → carrierRange L) ↦ co k.2 (u k.1))
        (centredOn (oneLaw L P E co ϑ i) (nearOn (matrixHom L) ϑ (Set.univ : Set C)) g) j *
          ((∑ k, s k * pairVec j k) * ∑ k, t k * pairVec j k) =
      ∫ u, centredOn (oneLaw L P E co ϑ i) (nearOn (matrixHom L) ϑ (Set.univ : Set C)) g u *
        ((∑ k, s k * co k.2 (u k.1)) * ∑ k, t k * co k.2 (u k.1)) ∂oneLaw L P E co ϑ i := by
  have := isProbabilityMeasure_oneLaw L H i
  have hae := oneLaw_ae (E := E) (P := P) (co := co) (ϑ := ϑ) L i
  have hm := measurableSet_nearOn (J := C) (unitaryHom_matrixHom L).cont ϑ Set.univ
  exact two_mul_responseSum_eq (response_one L H i hg hb0 hb hgk)
    (integrable_mul_legs (measurable_centredOn hm hg) (abs_centredOn_le hae hb0 hb)
      (measurable_leg L H) fun k u hu ↦ by
        refine abs_one_leg_le L H ?_ k
        by_contra k0
        exact hu (centredOn_of_notMem g k0)) s t

end One

end

end Aperanton.EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D
