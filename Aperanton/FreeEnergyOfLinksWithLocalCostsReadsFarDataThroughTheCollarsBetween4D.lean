/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D
import Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
import Aperanton.PairedSweepsAndTheTotalVariationOfTheSignedWilsonSeamSeries4D

/-!
# The free energy of links with local costs reads far data through the collars between

Namespace
`Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D`.

## What it binds

A joint potential `P (U, emb V)` of a parameter `U`, the fine field of a block step, and of finitely
many links `V`, the coarse ones, that is a sum of exponents `p U j (V j)` of single links and of
exponents `q t V` of terms of a few links, the cost (`SplitPotential`); the free energy
`F U = - log ∫ exp (- P (U, emb V)) dV` against the product of one probability law of the links
(`paramFree`, root 2694). Collars between two sets of links with the numbers of the crossing
(`CollarSetting`, roots 2885 and 2895). The sweeps of root 2868: `gibbsCov`, `sweep`,
`paired`, `step`, for the one law `lawWeight emb P U` of the links and the tests
`linkScore emb P U X`, the derivatives of the joint potential along a move `X` of the parameter.

## What it proves

1. THE LAW BEHIND THE FREE ENERGY (`integral_exp_split`, `potMean_eq_costMean`,
   `SplitPotential.potMean_eq`): the mean under the weight `exp (- P (U, emb V))` is the mean of
   INDEPENDENT links with the laws `exp (- p U j)`, divided by their masses, and the factors
   `exp (- q t)` of the terms.
2. THE DERIVATIVES (`SplitPotential.rightDers_free`): along moves of the parameter, the links held,
   the first is a mean, the second a mean less a covariance, the third a mean, three covariances and
   a third cumulant, which is a covariance with a product (`potCum3_eq_potCov`).
3. FAR DATA ENTER THROUGH THE COLLARS ALONE. The first derivative at one link changes by at most
   `2 M ∏ s ∈ σ, crossChance Δ m δ (mid s).card` between two parameters that agree inside of and in
   the collars (`SplitPotential.abs_rightDer_free_sub_le`), `M` the size of the derivative of the
   joint potential; the second derivative at two links on the two sides is at most
   `2 (M₁ M₂)` times the same product (`SplitPotential.abs_rightDers_two_free_le`); the third with
   one link inside and two outside at most `2 M₁ (M₃₂ + 4 M₂ M₃)` times the product
   (`SplitPotential.abs_rightDers_three_free_le`). Nothing is asked of the links inside, between and
   outside of the collars.
4. THE SAME DERIVATIVE AS A PAIRED SUM. Along two moves without a common term the second derivative
   is minus the covariance of the two tests under the one law of the links
   (`SplitPotential.rightDers_two_free_eq`), so minus the sum over all visits of all links of the
   paired signed hits of root 2868 (`SplitPotential.hasSum_paired`). Along every list of links
   that the second test does not read each paired hit is zero (`paired_abs_eq_zero`) and the
   covariance is that of the remainder, the history passing to the second test in the reverse order
   (`gibbsCov_sweep_of_not_read`); the collars bound this remainder by twice the size of the first
   test times the product of the chances times the root of the variance of the second
   (`SplitPotential.paired_through_collars`): root 2868 has the visits and two variances, the
   collars stand in the place of one of them.

## The proof

The density of the links is a product over the links times a product over the terms; divided by the
masses of the links it is the law of root 2885. The derivatives of a free energy along right
moves are cumulants (root 2694). The bounds are the influence and the covariance of root
2895. A conditional mean at a link leaves a function alone that does not read the link, so each
paired hit there is an integral of zero.

## The row

Root 2876 writes the normaliser of a step whose average runs over weighted paths, with any cost
of the coarse field, as such a free energy. Root 2866 has the third order of a level on a region
from the level below. Here the part of the outside in the derivatives at a place is bounded, at
every outside whose collars are clean.

## The constants at the values the hypotheses force

With a sharpness `κ` the size `M` of the derivative of the joint potential is of the order `κ` and
the product of `t` collars of one width falls below `κ ^ (- s t)`, so `t` of the order of a number
over `s` pays for `M`; AGAINST THE QUANTITY IT IS USED WITH, the member of the class of a level that
reads far data, which asks a fixed negative power of `κ` for each collar.

## The controls

No collar: the bounds are twice the sizes. Links without terms: the joint law is a product, the
second derivative at links with different rows is zero, and so is each paired hit. The forged claim
leaves the factor two out of the first bound.

## The field it works towards

The member of the class of a level that reads far data (the first derivative at one link changes by
a power of the inverse sharpness for each clean collar between the link and the change), the members
of the second and the third order at separated links, for the logarithm of the normaliser of a step
with an explicit cost, for the first clause of the statement on annulus orders (root 2371), the
second premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`expLaw`; `integrable_exp_neg`; `integral_exp_neg_pos`; `isProbabilityMeasure_expLaw`;
`integral_exp_split`; `potMean_eq_costMean`; `potMean_sub_mul_sub`; `potCum3_eq_potCov`;
`abs_potMean_le`; `linkLaws`; `termCosts`; `SplitPotential`; `SplitPotential.potMean_eq`;
`SplitPotential.paramMean_eq`; `SplitPotential.rightDers_free`; `CollarSetting`; `ReadsInside`;
`ReadsOutside`; `SplitPotential.abs_rightDer_free_sub_le`;
`SplitPotential.abs_rightDers_two_free_le`; `SplitPotential.abs_rightDers_three_free_le`;
`gibbsCov_exp_neg`; `exists_weight_exp_neg`; `condExp_of_not_read`; `sweep_of_not_read`;
`paired_abs_eq_zero`; `gibbsCov_sweep_of_not_read`; `lawWeight`; `linkScore`;
`bddMeas_lawPotential`; `bddMeas_linkScore`; `SplitPotential.rightDers_two_free_eq`;
`SplitPotential.hasSum_paired`; `SplitPotential.paired_through_collars`.

## The domain of the statements

Every finite set of links and terms, every compact second countable space of values with a
probability law, every smooth joint potential of the split form, every finite family of collars.
-/

namespace Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D

open MeasureTheory Finset Function
open scoped ENNReal ContDiff
open Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
open Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D

noncomputable section
/-! ### 1. A weight that splits into factors of the links and factors of the terms -/

section Split

variable {S : Type*} [MeasurableSpace S] {lam : Measure S} [IsProbabilityMeasure lam]

/-- **(1) `expLaw`.** The law of one link with the density `exp (-p)` against `lam`, divided by its
    mass. -/
def expLaw (lam : Measure S) (p : S → ℝ) : Measure S :=
  lam.withDensity fun v ↦ ENNReal.ofReal (Real.exp (-p v) / ∫ w, Real.exp (-p w) ∂lam)

/-- The density of a bounded exponent is integrable. -/
theorem integrable_exp_neg {p : S → ℝ} (hp : Measurable p) {C : ℝ} (hC : ∀ v, |p v| ≤ C) :
    Integrable (fun v ↦ Real.exp (-p v)) lam := by
  refine Integrable.of_bound (hp.neg.exp).aestronglyMeasurable (Real.exp C)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 ((neg_le_abs _).trans (hC v))

theorem integral_exp_neg_pos {p : S → ℝ} (hp : Measurable p) {C : ℝ} (hC : ∀ v, |p v| ≤ C) :
    0 < ∫ w, Real.exp (-p w) ∂lam :=
  integral_exp_pos (integrable_exp_neg hp hC)

theorem isProbabilityMeasure_expLaw {p : S → ℝ} (hp : Measurable p) {C : ℝ}
    (hC : ∀ v, |p v| ≤ C) : IsProbabilityMeasure (expLaw lam p) := by
  have hz := integral_exp_neg_pos (lam := lam) hp hC
  refine ⟨?_⟩
  unfold expLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg hp hC).div_const _)
      (Filter.Eventually.of_forall fun v ↦ div_nonneg (Real.exp_pos _).le hz.le),
    integral_div, div_self hz.ne', ENNReal.ofReal_one]

variable {J T : Type*} [Fintype J] [Fintype T] {rd : T → Finset J} {ω₀ : ℝ}

/-- **(1) `integral_exp_split`.** THE INTEGRAL OF A WEIGHT WHOSE EXPONENT IS A SUM OVER THE LINKS
    AND A SUM OVER THE TERMS is the product of the masses of the links times the integral against
    the law of independent links with the factors of the terms. -/
theorem integral_exp_split {p : J → S → ℝ} (hp : ∀ j, Measurable (p j)) {C : ℝ}
    (hC : ∀ j v, |p j v| ≤ C) {q : T → (J → S) → ℝ}
    (hE : LocalCosts rd (fun t V ↦ Real.exp (-q t V)) ω₀) (hω : 0 ≤ ω₀) (g : (J → S) → ℝ) :
    ∫ V, Real.exp (-(∑ j, p j (V j) + ∑ t, q t V)) * g V ∂Measure.pi (fun _ : J ↦ lam) =
      (∏ j, ∫ w, Real.exp (-p j w) ∂lam) *
        ∫ V, g V ∂costLaw (fun j ↦ expLaw lam (p j)) fun t V ↦ Real.exp (-q t V) := by
  have hz : ∀ j, 0 < ∫ w, Real.exp (-p j w) ∂lam := fun j ↦ integral_exp_neg_pos (hp j) (hC j)
  have hpr : ∀ j, IsProbabilityMeasure (expLaw lam (p j)) := fun j ↦
    isProbabilityMeasure_expLaw (hp j) (hC j)
  have hk : ∀ j, Measurable fun v ↦
      ENNReal.ofReal (Real.exp (-p j v) / ∫ w, Real.exp (-p j w) ∂lam) := fun j ↦
    ((hp j).neg.exp.div_const _).ennreal_ofReal
  have hs : ∀ j, SigmaFinite (lam.withDensity fun v ↦
      ENNReal.ofReal (Real.exp (-p j v) / ∫ w, Real.exp (-p j w) ∂lam)) := fun j ↦ by
    have := hpr j
    change SigmaFinite (expLaw lam (p j))
    infer_instance
  have h1 : Measure.pi (fun j ↦ expLaw lam (p j)) =
      (Measure.pi fun _ : J ↦ lam).withDensity fun V ↦ ∏ j,
        ENNReal.ofReal (Real.exp (-p j (V j)) / ∫ w, Real.exp (-p j w) ∂lam) :=
    pi_withDensity (fun _ : J ↦ lam) hk
  have hm : Measurable fun V : J → S ↦ ∏ j,
      ENNReal.ofReal (Real.exp (-p j (V j)) / ∫ w, Real.exp (-p j w) ∂lam) :=
    Finset.measurable_prod _ fun j _ ↦ (hk j).comp (measurable_pi_apply j)
  rw [hE.integral_costLaw hω, h1, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun V ↦ ENNReal.prod_lt_top fun j _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_prod, smul_eq_mul]
  have h2 : ∏ j, (ENNReal.ofReal (Real.exp (-p j (V j)) / ∫ w, Real.exp (-p j w) ∂lam)).toReal =
      (∏ j, Real.exp (-p j (V j))) / ∏ j, ∫ w, Real.exp (-p j w) ∂lam := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ ↦
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (hz j).le)
  have h3 : (∏ j, ∫ w, Real.exp (-p j w) ∂lam) ≠ 0 := (prod_pos fun j _ ↦ hz j).ne'
  rw [h2, neg_add, Real.exp_add, ← sum_neg_distrib, ← sum_neg_distrib, Real.exp_sum,
    Real.exp_sum]
  field_simp

/-- **(1) `potMean_eq_costMean`.** THE MEAN UNDER SUCH A WEIGHT IS THE MEAN OF INDEPENDENT LINKS
    WITH LOCAL COSTS. -/
theorem potMean_eq_costMean {p : J → S → ℝ} (hp : ∀ j, Measurable (p j)) {C : ℝ}
    (hC : ∀ j v, |p j v| ≤ C) {q : T → (J → S) → ℝ}
    (hE : LocalCosts rd (fun t V ↦ Real.exp (-q t V)) ω₀) (hω : 0 ≤ ω₀) (g : (J → S) → ℝ) :
    potMean (Measure.pi fun _ : J ↦ lam) (fun V ↦ ∑ j, p j (V j) + ∑ t, q t V) g =
      costMean (fun j ↦ expLaw lam (p j)) (fun t V ↦ Real.exp (-q t V)) g := by
  have h1 := integral_exp_split (lam := lam) hp hC hE hω g
  have h2 := integral_exp_split (lam := lam) hp hC hE hω fun _ ↦ 1
  simp only [mul_one, integral_const, smul_eq_mul] at h2
  have h3 : (∏ j, ∫ w, Real.exp (-p j w) ∂lam) ≠ 0 :=
    (prod_pos fun j _ ↦ integral_exp_neg_pos (hp j) (hC j)).ne'
  unfold potMean costMean
  rw [h1, h2, mul_div_mul_left _ _ h3]

end Split

/-! ### 2. The free energy of links with local costs -/

section Cumulant

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of a product of two functions, each less a number. -/
theorem potMean_sub_mul_sub (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ B C : Ω → ℝ}
    (hΦ : BddMeas Φ) (hB : BddMeas B) (hC : BddMeas C) (b c : ℝ) :
    potMean μ Φ (fun ξ ↦ (B ξ - b) * (C ξ - c)) =
      potMean μ Φ (fun ξ ↦ B ξ * C ξ) - c * potMean μ Φ B - b * potMean μ Φ C + b * c := by
  have e : (fun ξ ↦ (B ξ - b) * (C ξ - c)) = fun ξ ↦ 1 * (B ξ * C ξ) +
      (-c * B ξ + (-b * C ξ + b * c)) := funext fun ξ ↦ by ring
  rw [e, potMean_mul_add μ hΦ (bddMeas_mul hB hC) (bddMeas_add (bddMeas_const_mul _ hB)
    (bddMeas_add (bddMeas_const_mul _ hC) (bddMeas_const _))),
    potMean_mul_add μ hΦ hB (bddMeas_add (bddMeas_const_mul _ hC) (bddMeas_const _)),
    potMean_mul_add μ hΦ hC (bddMeas_const _), potMean_const μ hΦ]
  ring

/-- The third cumulant is the covariance of one function with the product of the other two, each
    less its mean. -/
theorem potCum3_eq_potCov (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B C : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) (hC : BddMeas C) :
    potCum3 μ Φ A B C =
      potCov μ Φ A fun ξ ↦ (B ξ - potMean μ Φ B) * (C ξ - potMean μ Φ C) := by
  have hAB := bddMeas_mul hA hB
  have hAC := bddMeas_mul hA hC
  have hABC := bddMeas_mul hAB hC
  have e1 : ∀ b c : ℝ, potMean μ Φ (fun ξ ↦ A ξ * ((B ξ - b) * (C ξ - c))) =
      potMean μ Φ (fun ξ ↦ A ξ * B ξ * C ξ) - c * potMean μ Φ (fun ξ ↦ A ξ * B ξ) -
        b * potMean μ Φ (fun ξ ↦ A ξ * C ξ) + b * c * potMean μ Φ A := by
    intro b c
    have e : (fun ξ ↦ A ξ * ((B ξ - b) * (C ξ - c))) = fun ξ ↦ 1 * (A ξ * B ξ * C ξ) +
        (-c * (A ξ * B ξ) + (-b * (A ξ * C ξ) + b * c * A ξ)) := funext fun ξ ↦ by ring
    rw [e, potMean_mul_add μ hΦ hABC (bddMeas_add (bddMeas_const_mul _ hAB)
      (bddMeas_add (bddMeas_const_mul _ hAC) (bddMeas_const_mul _ hA))),
      potMean_mul_add μ hΦ hAB (bddMeas_add (bddMeas_const_mul _ hAC) (bddMeas_const_mul _ hA)),
      potMean_mul_add μ hΦ hAC (bddMeas_const_mul _ hA), potMean_const_mul]
    ring
  unfold potCum3 potCov
  rw [e1, potMean_sub_mul_sub μ hΦ hB hC]
  ring

/-- A mean is at most the size of its function. -/
theorem abs_potMean_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ B : Ω → ℝ} (hΦ : BddMeas Φ)
    (hB : BddMeas B) {M : ℝ} (hM : ∀ ξ, |B ξ| ≤ M) : |potMean μ Φ B| ≤ M := by
  have h1 := potMean_nonneg μ Φ (A := fun ξ ↦ -1 * B ξ + M) fun ξ ↦ by
    have := abs_le.1 (hM ξ)
    linarith
  have h2 := potMean_nonneg μ Φ (A := fun ξ ↦ 1 * B ξ + M) fun ξ ↦ by
    have := abs_le.1 (hM ξ)
    linarith
  rw [potMean_mul_add μ hΦ hB (bddMeas_const M), potMean_const μ hΦ] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Cumulant

section Free

variable {J T S : Type*} [Fintype J] [Fintype T] [MeasurableSpace S]

/-- The laws of the links with the exponents `p U` at the parameter `U`. -/
def linkLaws {E : Type*} (lam : Measure S) (p : E → J → S → ℝ) (U : E) (j : J) : Measure S :=
  expLaw lam (p U j)

/-- The factors of the terms with the exponents `q`. -/
def termCosts (q : T → (J → S) → ℝ) (t : T) (V : J → S) : ℝ := Real.exp (-q t V)

variable [TopologicalSpace S] {E F : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormedRing F]
  [NormedAlgebra ℝ F]

/-- **(2) `SplitPotential`.** A JOINT POTENTIAL OF A PARAMETER `U` AND OF THE LINKS `V`, smooth on
    the matrices, that is a sum of exponents `p U j` of single links, which hold the parameter, and
    of exponents `q t` of terms of a few links, the costs, whose factors lie between `ω₀` and
    one. -/
structure SplitPotential (emb : (J → S) → F) (P : E × F → ℝ) (p : E → J → S → ℝ)
    (q : T → (J → S) → ℝ) (rd : T → Finset J) (ω₀ : ℝ) : Prop where
  emb_cont : Continuous emb
  smooth : ContDiff ℝ ∞ P
  split : ∀ U V, P (U, emb V) = ∑ j, p U j (V j) + ∑ t, q t V
  cont : ∀ U j, Continuous (p U j)
  costs : LocalCosts rd (termCosts q) ω₀
  pos : 0 < ω₀

variable [CompactSpace S] [SecondCountableTopology S] [BorelSpace S] {lam : Measure S}
  [IsProbabilityMeasure lam] {emb : (J → S) → F} {P : E × F → ℝ} {p : E → J → S → ℝ}
  {q : T → (J → S) → ℝ} {rd : T → Finset J} {ω₀ : ℝ}

omit [SecondCountableTopology S] in
/-- **(2) THE MEAN UNDER A SPLIT POTENTIAL IS THE MEAN OF INDEPENDENT LINKS WITH LOCAL COSTS.** -/
theorem SplitPotential.potMean_eq (h : SplitPotential emb P p q rd ω₀) (g : (J → S) → ℝ) (U : E) :
    potMean (Measure.pi fun _ : J ↦ lam) (fun V ↦ P (U, emb V)) g =
      costMean (linkLaws lam p U) (termCosts q) g := by
  have hb : ∀ j, ∃ C, ∀ v, |p U j v| ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set S)).exists_bound_of_continuousOn
      (h.cont U j).continuousOn
    exact ⟨C, fun v ↦ hC v (Set.mem_univ v)⟩
  choose C hC using hb
  have hC' : ∀ j v, |p U j v| ≤ ∑ i, |C i| := fun j v ↦
    (hC j v).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg _) (mem_univ j)))
  have e : (fun V ↦ P (U, emb V)) = fun V ↦ ∑ j, p U j (V j) + ∑ t, q t V :=
    funext (h.split U)
  rw [e]
  exact potMean_eq_costMean (fun j ↦ (h.cont U j).measurable) hC' h.costs h.pos.le _

omit [SecondCountableTopology S] in
theorem SplitPotential.paramMean_eq (h : SplitPotential emb P p q rd ω₀) (Q : E × F → ℝ) (U : E) :
    paramMean (Measure.pi fun _ : J ↦ lam) emb P Q U =
      costMean (linkLaws lam p U) (termCosts q) fun V ↦ Q (U, emb V) :=
  h.potMean_eq _ U

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **(2) The derivatives of the free energy along the moves `X₁`, `X₂`, `X₃` of the parameter**,
    the links held: means, covariances and a third cumulant of independent links with local
    costs. -/
theorem SplitPotential.rightDers_free (h : SplitPotential emb P p q rd ω₀) (X₁ X₂ X₃ U : E) :
    rightDer X₁ (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U =
        paramMean (Measure.pi fun _ : J ↦ lam) emb P (rightDer (X₁, 0) P) U ∧
      rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U =
        paramMean (Measure.pi fun _ : J ↦ lam) emb P (rightDers [(X₂, 0), (X₁, 0)] P) U -
          paramCov (Measure.pi fun _ : J ↦ lam) emb P (rightDer (X₁, 0) P) (rightDer (X₂, 0) P)
            U ∧
      rightDers [X₃, X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U =
        paramMean (Measure.pi fun _ : J ↦ lam) emb P
            (rightDers [(X₃, 0), (X₂, 0), (X₁, 0)] P) U -
          paramCov (Measure.pi fun _ : J ↦ lam) emb P (rightDers [(X₂, 0), (X₁, 0)] P)
            (rightDer (X₃, 0) P) U -
          (paramCov (Measure.pi fun _ : J ↦ lam) emb P (rightDers [(X₃, 0), (X₁, 0)] P)
              (rightDer (X₂, 0) P) U +
            paramCov (Measure.pi fun _ : J ↦ lam) emb P (rightDer (X₁, 0) P)
              (rightDers [(X₃, 0), (X₂, 0)] P) U -
            paramCumThree (Measure.pi fun _ : J ↦ lam) emb P (rightDer (X₁, 0) P)
              (rightDer (X₂, 0) P) (rightDer (X₃, 0) P) U) := by
  have h0 : LawInvariant (Measure.pi fun _ : J ↦ lam) emb (rightField (0 : F)) := by
    have e : rightField (0 : F) = 0 := map_zero (ContinuousLinearMap.mul ℝ F).flip
    rw [e]
    exact lawInvariant_zero _ _
  exact rightDers_paramFree_three h.emb_cont h0 h0 h0 h.smooth U

end Free

/-! ### 3. The derivatives read far data through the collars alone -/

section Through

variable {J T S κ : Type*} [Fintype J] [DecidableEq J] [Fintype T] [MeasurableSpace S]

/-- **(3) `CollarSetting`.** A finite family of collars with the numbers of the crossing at every
    link of their middle layers. -/
structure CollarSetting (rd : T → Finset J) (nb : J → Finset J) (hgt : J → J → ℕ)
    (n a Δ K m : ℕ) (σ : Finset κ) (inn mid col : κ → Finset J) (bad : J → Set S)
    (ω₀ δ : ℝ) : Prop where
  collars : Collars nb hgt n σ inn mid col
  dev_nonneg : 0 ≤ δ
  meas_bad : ∀ i, MeasurableSet (bad i)
  terms : TermsNear rd nb a
  numbers : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω₀ δ

/-- **(3) `ReadsInside`.** A function that reads links inside of every collar. -/
def ReadsInside (σ : Finset κ) (inn : κ → Finset J) (f : (J → S) → ℝ) : Prop :=
  ∀ s ∈ σ, ∀ V V', (∀ j ∈ inn s, V j = V' j) → f V = f V'

/-- **(3) `ReadsOutside`.** A function that reads links outside of every collar. -/
def ReadsOutside (σ : Finset κ) (inn col : κ → Finset J) (g : (J → S) → ℝ) : Prop :=
  ∀ s ∈ σ, ∀ V V', (∀ j, j ∉ inn s ∪ col s → V j = V' j) → g V = g V'

variable [TopologicalSpace S] [CompactSpace S] [SecondCountableTopology S] [BorelSpace S]
  {lam : Measure S} [IsProbabilityMeasure lam] {E F : Type} [NormedRing E] [NormedAlgebra ℝ E]
  [FiniteDimensional ℝ E] [NormedRing F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  {emb : (J → S) → F} {P : E × F → ℝ} {p : E → J → S → ℝ} {q : T → (J → S) → ℝ}
  {rd : T → Finset J} {nb : J → Finset J} {hgt : J → J → ℕ} {n a Δ K m : ℕ} {σ : Finset κ}
  {inn mid col : κ → Finset J} {bad : J → Set S} {ω₀ δ : ℝ}

/-- **(3) THE FIRST DERIVATIVE AT ONE LINK CHANGES BY AT MOST THE PRODUCT OF THE CHANCES OF THE
    CROSSINGS.** Two parameters that give the links inside of and in the collars the same exponents
    and the potential the same derivative there; elsewhere they are any two. -/
theorem SplitPotential.abs_rightDer_free_sub_le (h : SplitPotential emb P p q rd ω₀)
    (hS : CollarSetting rd nb hgt n a Δ K m σ inn mid col bad ω₀ δ) {U U' X X' : E}
    (hU : CollarLaw rd hgt n σ mid bad ω₀ δ (linkLaws lam p U) (termCosts q))
    (hU' : CollarLaw rd hgt n σ mid bad ω₀ δ (linkLaws lam p U') (termCosts q))
    (hsame : ∀ s ∈ σ, ∀ j ∈ inn s ∪ col s, p U j = p U' j)
    (hscore : ∀ V, rightDer ((X', 0) : E × F) P (U', emb V) =
      rightDer ((X, 0) : E × F) P (U, emb V)) {M : ℝ}
    (hM : ∀ V, |rightDer ((X, 0) : E × F) P (U, emb V)| ≤ M)
    (hin : ReadsInside σ inn fun V ↦ rightDer ((X, 0) : E × F) P (U, emb V)) :
    |rightDer X (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U -
        rightDer X' (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U'| ≤
      2 * M * ∏ s ∈ σ, crossChance Δ m δ (mid s).card := by
  have e : (fun V ↦ rightDer ((X', 0) : E × F) P (U', emb V)) =
      fun V ↦ rightDer ((X, 0) : E × F) P (U, emb V) := funext hscore
  rw [(h.rightDers_free X 0 0 U).1, (h.rightDers_free X' 0 0 U').1, h.paramMean_eq,
    h.paramMean_eq, e]
  refine abs_costMean_sub_le_of_collars hS.collars h.pos hS.dev_nonneg hS.meas_bad hS.terms
    hS.numbers hU hU' (fun _ _ _ _ ↦ rfl) (fun s hs j hj ↦ ?_)
    (bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U).1 hM hin
  unfold linkLaws
  rw [hsame s hs j hj]

/-- **(3) THE SECOND DERIVATIVE AT TWO LINKS ON THE TWO SIDES OF THE COLLARS** is at most the
    product of the chances of the crossings times twice the sizes of the two derivatives of the
    potential. -/
theorem SplitPotential.abs_rightDers_two_free_le (h : SplitPotential emb P p q rd ω₀)
    (hS : CollarSetting rd nb hgt n a Δ K m σ inn mid col bad ω₀ δ) {U X₁ X₂ : E}
    (hU : CollarLaw rd hgt n σ mid bad ω₀ δ (linkLaws lam p U) (termCosts q))
    (h21 : ∀ V, rightDers [((X₂, 0) : E × F), (X₁, 0)] P (U, emb V) = 0) {M₁ M₂ : ℝ}
    (hM₁ : ∀ V, |rightDer ((X₁, 0) : E × F) P (U, emb V)| ≤ M₁)
    (hM₂ : ∀ V, |rightDer ((X₂, 0) : E × F) P (U, emb V)| ≤ M₂)
    (hin : ReadsInside σ inn fun V ↦ rightDer ((X₁, 0) : E × F) P (U, emb V))
    (hout : ReadsOutside σ inn col fun V ↦ rightDer ((X₂, 0) : E × F) P (U, emb V)) :
    |rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U| ≤
      2 * (M₁ * M₂) * ∏ s ∈ σ, crossChance Δ m δ (mid s).card := by
  have e0 : paramMean (Measure.pi fun _ : J ↦ lam) emb P
      (rightDers [((X₂, 0) : E × F), (X₁, 0)] P) U = 0 := by
    unfold paramMean potMean
    simp only [h21, mul_zero, integral_zero, zero_div]
  rw [(h.rightDers_free X₁ X₂ 0 U).2.1, e0, zero_sub, abs_neg]
  unfold paramCov
  rw [h.paramMean_eq, h.paramMean_eq, h.paramMean_eq]
  exact abs_costCov_le_of_collars hS.collars h.pos hS.dev_nonneg hS.meas_bad hS.terms hS.numbers
    hU (bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U).1
    (bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U).1 hM₁ hM₂ hin hout

/-- **(3) THE THIRD DERIVATIVE WITH ONE LINK INSIDE OF THE COLLARS AND TWO OUTSIDE**: a covariance
    and a third cumulant, each through every collar. -/
theorem SplitPotential.abs_rightDers_three_free_le (h : SplitPotential emb P p q rd ω₀)
    (hS : CollarSetting rd nb hgt n a Δ K m σ inn mid col bad ω₀ δ) {U X₁ X₂ X₃ : E}
    (hU : CollarLaw rd hgt n σ mid bad ω₀ δ (linkLaws lam p U) (termCosts q))
    (h21 : ∀ V, rightDers [((X₂, 0) : E × F), (X₁, 0)] P (U, emb V) = 0)
    (h31 : ∀ V, rightDers [((X₃, 0) : E × F), (X₁, 0)] P (U, emb V) = 0)
    (h321 : ∀ V, rightDers [((X₃, 0) : E × F), (X₂, 0), (X₁, 0)] P (U, emb V) = 0)
    {M₁ M₂ M₃ M₃₂ : ℝ} (hM₁ : ∀ V, |rightDer ((X₁, 0) : E × F) P (U, emb V)| ≤ M₁)
    (hM₂ : ∀ V, |rightDer ((X₂, 0) : E × F) P (U, emb V)| ≤ M₂)
    (hM₃ : ∀ V, |rightDer ((X₃, 0) : E × F) P (U, emb V)| ≤ M₃)
    (hM₃₂ : ∀ V, |rightDers [((X₃, 0) : E × F), (X₂, 0)] P (U, emb V)| ≤ M₃₂)
    (hin : ReadsInside σ inn fun V ↦ rightDer ((X₁, 0) : E × F) P (U, emb V))
    (hout₂ : ReadsOutside σ inn col fun V ↦ rightDer ((X₂, 0) : E × F) P (U, emb V))
    (hout₃ : ReadsOutside σ inn col fun V ↦ rightDer ((X₃, 0) : E × F) P (U, emb V))
    (hout₃₂ : ReadsOutside σ inn col fun V ↦
      rightDers [((X₃, 0) : E × F), (X₂, 0)] P (U, emb V)) :
    |rightDers [X₃, X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U| ≤
      2 * (M₁ * (M₃₂ + 4 * (M₂ * M₃))) * ∏ s ∈ σ, crossChance Δ m δ (mid s).card := by
  set μ : Measure (J → S) := Measure.pi fun _ : J ↦ lam with hμ
  set Φ : (J → S) → ℝ := fun V ↦ P (U, emb V) with hΦdef
  have hΦ : BddMeas Φ := bddMeas_param h.emb_cont h.smooth.continuous U
  set A : (J → S) → ℝ := fun V ↦ rightDer ((X₁, 0) : E × F) P (U, emb V) with hAdef
  set B : (J → S) → ℝ := fun V ↦ rightDer ((X₂, 0) : E × F) P (U, emb V) with hBdef
  set C : (J → S) → ℝ := fun V ↦ rightDer ((X₃, 0) : E × F) P (U, emb V) with hCdef
  have hA : BddMeas A :=
    bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U
  have hB : BddMeas B :=
    bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U
  have hC : BddMeas C :=
    bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U
  have hD : BddMeas fun V ↦ rightDers [((X₃, 0) : E × F), (X₂, 0)] P (U, emb V) :=
    bddMeas_param h.emb_cont (contDiff_rightDers h.smooth _).continuous U
  have e0 : paramMean μ emb P (rightDers [((X₃, 0) : E × F), (X₂, 0), (X₁, 0)] P) U = 0 := by
    unfold paramMean potMean
    simp only [h321, mul_zero, integral_zero, zero_div]
  have e1 : paramCov μ emb P (rightDers [((X₂, 0) : E × F), (X₁, 0)] P) (rightDer (X₃, 0) P) U =
      0 := by
    unfold paramCov paramMean potMean
    simp only [h21, zero_mul, mul_zero, integral_zero, zero_div, sub_self]
  have e2 : paramCov μ emb P (rightDers [((X₃, 0) : E × F), (X₁, 0)] P) (rightDer (X₂, 0) P) U =
      0 := by
    unfold paramCov paramMean potMean
    simp only [h31, zero_mul, mul_zero, integral_zero, zero_div, sub_self]
  set c := ∏ s ∈ σ, crossChance Δ m δ (mid s).card with hc
  set b₀ := potMean μ Φ B with hb₀
  set c₀ := potMean μ Φ C with hc₀
  have hb : |b₀| ≤ M₂ := abs_potMean_le μ hΦ hB hM₂
  have hc1 : |c₀| ≤ M₃ := abs_potMean_le μ hΦ hC hM₃
  have hKm : Measurable fun V ↦ (B V - b₀) * (C V - c₀) :=
    (hB.1.sub_const _).mul (hC.1.sub_const _)
  have hK : ∀ V, |(B V - b₀) * (C V - c₀)| ≤ 4 * (M₂ * M₃) := by
    intro V
    rw [abs_mul]
    have h1 : |B V - b₀| ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith [hM₂ V])
    have h2 : |C V - c₀| ≤ 2 * M₃ := (abs_sub _ _).trans (by linarith [hM₃ V])
    calc |B V - b₀| * |C V - c₀| ≤ 2 * M₂ * (2 * M₃) :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = 4 * (M₂ * M₃) := by ring
  have hKout : ReadsOutside σ inn col fun V ↦ (B V - b₀) * (C V - c₀) := fun s hs V V' hV ↦ by
    have h1 : B V = B V' := hout₂ s hs V V' hV
    have h2 : C V = C V' := hout₃ s hs V V' hV
    simp only [h1, h2]
  have k1 : |paramCov μ emb P (rightDer (X₁, 0) P)
      (rightDers [((X₃, 0) : E × F), (X₂, 0)] P) U| ≤ 2 * (M₁ * M₃₂) * c := by
    unfold paramCov
    rw [h.paramMean_eq, h.paramMean_eq, h.paramMean_eq]
    exact abs_costCov_le_of_collars hS.collars h.pos hS.dev_nonneg hS.meas_bad hS.terms hS.numbers
      hU hA.1 hD.1 hM₁ hM₃₂ hin hout₃₂
  have k2 : |paramCumThree μ emb P (rightDer (X₁, 0) P) (rightDer (X₂, 0) P)
      (rightDer ((X₃, 0) : E × F) P) U| ≤ 2 * (M₁ * (4 * (M₂ * M₃))) * c := by
    have h1 : paramCumThree μ emb P (rightDer (X₁, 0) P) (rightDer (X₂, 0) P)
        (rightDer ((X₃, 0) : E × F) P) U = potCum3 μ Φ A B C := rfl
    have m1 := h.potMean_eq (lam := lam) (fun V ↦ A V * ((B V - b₀) * (C V - c₀))) U
    have m2 := h.potMean_eq (lam := lam) A U
    have m3 := h.potMean_eq (lam := lam) (fun V ↦ (B V - b₀) * (C V - c₀)) U
    have k := abs_costCov_le_of_collars hS.collars h.pos hS.dev_nonneg hS.meas_bad hS.terms
      hS.numbers hU hA.1 hKm hM₁ hK hin hKout
    rw [← m1, ← m2, ← m3] at k
    rw [h1, potCum3_eq_potCov μ hΦ hA hB hC]
    exact k
  rw [(h.rightDers_free X₁ X₂ X₃ U).2.2, e0, e1, e2, zero_sub_zero, zero_add, zero_sub, abs_neg]
  refine (abs_sub _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  ring

end Through

/-! ### 4. The paired sweeps of the same law -/

section Paired

open Aperanton.WilsonPropagation Aperanton.WilsonPairedSweeps
open Aperanton.CutSlabHeatBathCrossover4D (gibbsCov)

variable {J S : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace S] {lam : Measure S}
  [IsProbabilityMeasure lam]

omit [DecidableEq J] in
/-- The covariance of the Gibbs weight `exp (-Φ)` is the covariance under the potential `Φ`. -/
theorem gibbsCov_exp_neg {Φ f g : (J → S) → ℝ} (hΦ : BddMeas Φ) (hf : BddMeas f)
    (hg : BddMeas g) : gibbsCov lam (fun V ↦ Real.exp (-Φ V)) f g =
      potCov (Measure.pi fun _ : J ↦ lam) Φ f g := by
  have h1 : gibbsCov lam (fun V ↦ Real.exp (-Φ V)) f g =
      potMean (Measure.pi fun _ : J ↦ lam) Φ fun V ↦
        (f V - potMean (Measure.pi fun _ : J ↦ lam) Φ f) *
          (g V - potMean (Measure.pi fun _ : J ↦ lam) Φ g) := rfl
  rw [h1, potMean_sub_mul_sub _ hΦ hf hg]
  unfold potCov
  ring

omit [Fintype J] [DecidableEq J] in
/-- The weight of a bounded potential lies between two positive numbers. -/
theorem exists_weight_exp_neg {Φ : (J → S) → ℝ} (hΦ : BddMeas Φ) :
    ∃ m M, Aperanton.Measure.Weight (fun V ↦ Real.exp (-Φ V)) m M := by
  obtain ⟨h1, C, hC⟩ := hΦ
  exact ⟨Real.exp (-C), Real.exp C, h1.neg.exp, Real.exp_pos _,
    fun V ↦ Real.exp_le_exp.2 (neg_le_neg ((le_abs_self _).trans (hC V))),
    fun V ↦ Real.exp_le_exp.2 ((neg_le_abs _).trans (hC V))⟩

variable {W : (J → S) → ℝ} {m₀ M₀ : ℝ}

omit [Fintype J] in
/-- The conditional mean at a link leaves a function alone that does not read this link. -/
theorem condExp_of_not_read [Finite J] (hW : Aperanton.Measure.Weight W m₀ M₀) {e : J}
    {g : (J → S) → ℝ} (hg : ∀ V v, g (update V e v) = g V) :
    Aperanton.Measure.condExp lam W e g = g := by
  have := Fintype.ofFinite J
  have := nonempty_of_isProbabilityMeasure lam
  funext V
  unfold Aperanton.Measure.condExp
  simp_rw [hg]
  rw [integral_mul_const, Aperanton.Measure.cond_integral hW, one_mul]

omit [Fintype J] in
/-- A sweep along links that a function does not read leaves it alone. -/
theorem sweep_of_not_read [Finite J] (hW : Aperanton.Measure.Weight W m₀ M₀) {H : List J}
    {g : (J → S) → ℝ} (hg : ∀ e ∈ H, ∀ V v, g (update V e v) = g V) :
    Aperanton.Measure.sweep lam W H g = g := by
  induction H with
  | nil => rfl
  | cons e H ih =>
    rw [Aperanton.Measure.sweep, condExp_of_not_read hW (hg e List.mem_cons_self)]
    exact ih fun i hi ↦ hg i (List.mem_cons_of_mem _ hi)

/-- **(4) `paired_abs_eq_zero`.** THE PAIRED HITS AT LINKS THAT THE SECOND TEST DOES NOT READ ARE
    ZERO, each of them, along every list and with every number of visits. -/
theorem paired_abs_eq_zero (hW : Aperanton.Measure.Weight W m₀ M₀) {H : List J}
    {f g : (J → S) → ℝ} (hg : ∀ e ∈ H, ∀ V v, g (update V e v) = g V) :
    paired lam W abs H f g = 0 := by
  induction H generalizing f with
  | nil => rfl
  | cons e H ih =>
    have h1 : Aperanton.Measure.condExp lam W e g = g :=
      condExp_of_not_read hW (hg e List.mem_cons_self)
    have h2 : hit lam W e f g = 0 := by
      unfold hit
      simp_rw [h1, sub_self, mul_zero]
      simp [Aperanton.Measure.gibbs]
    rw [paired, h2, abs_zero, zero_add, h1]
    exact ih fun i hi ↦ hg i (List.mem_cons_of_mem _ hi)

/-- **(4) `gibbsCov_sweep_of_not_read`.** THE WHOLE COVARIANCE IS IN THE REMAINDER: the first test
    swept along links that the second does not read has the covariance of the test itself. The
    history passes to the second test in the reverse order, where it does nothing. -/
theorem gibbsCov_sweep_of_not_read (hW : Aperanton.Measure.Weight W m₀ M₀) {H : List J}
    {f g : (J → S) → ℝ} (hf : BddMeas f) (hg : BddMeas g)
    (hgH : ∀ e ∈ H, ∀ V v, g (update V e v) = g V) :
    gibbsCov lam W (Aperanton.Measure.sweep lam W H f) g = gibbsCov lam W f g := by
  have := nonempty_of_isProbabilityMeasure lam
  obtain ⟨hf1, K, hK⟩ := hf
  obtain ⟨hg1, K', hK'⟩ := hg
  rw [adjoint_history lam hW ⟨hf1, hK⟩ ⟨hg1, hK'⟩ H,
    sweep_of_not_read hW fun e he ↦ hgH e (List.mem_reverse.1 he)]

end Paired

section Bridge

open Aperanton.WilsonPropagation Aperanton.WilsonPairedSweeps
open Aperanton.CutSlabHeatBathCrossover4D (gibbsCov)

variable {J T S κ : Type*} [Fintype J] [DecidableEq J] [Fintype T] [MeasurableSpace S]
  {E F : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormedRing F] [NormedAlgebra ℝ F]

/-- **(4) `lawWeight`.** The weight of the links at the parameter `U`, against the product of the
    laws `lam` of the links: the one law of both tests. -/
def lawWeight (emb : (J → S) → F) (P : E × F → ℝ) (U : E) (V : J → S) : ℝ :=
  Real.exp (-P (U, emb V))

/-- **(4) `linkScore`.** The test of a move `X` of the parameter: the derivative of the joint
    potential along it, a function of the links. -/
def linkScore (emb : (J → S) → F) (P : E × F → ℝ) (U X : E) (V : J → S) : ℝ :=
  rightDer ((X, 0) : E × F) P (U, emb V)

variable [TopologicalSpace S] [CompactSpace S] [SecondCountableTopology S] [BorelSpace S]
  {lam : Measure S} [IsProbabilityMeasure lam] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {emb : (J → S) → F} {P : E × F → ℝ} {p : E → J → S → ℝ} {q : T → (J → S) → ℝ}
  {rd : T → Finset J} {nb : J → Finset J} {hgt : J → J → ℕ} {n a Δ K m : ℕ} {σ : Finset κ}
  {inn mid col : κ → Finset J} {bad : J → Set S} {ω₀ δ : ℝ}

omit [DecidableEq J] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem bddMeas_lawPotential (h : SplitPotential emb P p q rd ω₀) (U : E) :
    BddMeas fun V : J → S ↦ P (U, emb V) :=
  bddMeas_param h.emb_cont h.smooth.continuous U

omit [DecidableEq J] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem bddMeas_linkScore (h : SplitPotential emb P p q rd ω₀) (U X : E) :
    BddMeas (linkScore emb P U X) :=
  bddMeas_param h.emb_cont (contDiff_rightDer h.smooth _).continuous U

omit [DecidableEq J] in
/-- **(4) `SplitPotential.rightDers_two_free_eq`.** THE SECOND DERIVATIVE OF THE FREE ENERGY ALONG
    TWO MOVES WITHOUT A COMMON TERM IS MINUS THE COVARIANCE OF THE TWO TESTS UNDER THE ONE LAW. -/
theorem SplitPotential.rightDers_two_free_eq (h : SplitPotential emb P p q rd ω₀) {U X₁ X₂ : E}
    (h21 : ∀ V, rightDers [((X₂, 0) : E × F), (X₁, 0)] P (U, emb V) = 0) :
    rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U =
      -gibbsCov lam (lawWeight emb P U) (linkScore emb P U X₁) (linkScore emb P U X₂) := by
  have e0 : paramMean (Measure.pi fun _ : J ↦ lam) emb P
      (rightDers [((X₂, 0) : E × F), (X₁, 0)] P) U = 0 := by
    unfold paramMean potMean
    simp only [h21, mul_zero, integral_zero, zero_div]
  have e1 : gibbsCov lam (lawWeight emb P U) (linkScore emb P U X₁) (linkScore emb P U X₂) =
      paramCov (Measure.pi fun _ : J ↦ lam) emb P (rightDer (X₁, 0) P) (rightDer (X₂, 0) P) U :=
    gibbsCov_exp_neg (bddMeas_lawPotential h U) (bddMeas_linkScore h U X₁)
      (bddMeas_linkScore h U X₂)
  rw [(h.rightDers_free X₁ X₂ 0 U).2.1, e0, zero_sub, e1]

/-- **(4) `SplitPotential.hasSum_paired`.** THIS DERIVATIVE IS MINUS THE SUM OF THE PAIRED SIGNED
    HITS over all visits of all links, both tests swept together. -/
theorem SplitPotential.hasSum_paired (h : SplitPotential emb P p q rd ω₀) {U X₁ X₂ : E}
    (h21 : ∀ V, rightDers [((X₂, 0) : E × F), (X₁, 0)] P (U, emb V) = 0) :
    HasSum (step lam (lawWeight emb P U) id (linkScore emb P U X₁) (linkScore emb P U X₂))
      (-rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ lam) emb P) U) := by
  have := nonempty_of_isProbabilityMeasure lam
  obtain ⟨m₀, M₀, hW⟩ := exists_weight_exp_neg (bddMeas_lawPotential h U)
  obtain ⟨h1, K₁, hK₁⟩ := bddMeas_linkScore h U X₁
  obtain ⟨h2, K₂, hK₂⟩ := bddMeas_linkScore h U X₂
  rw [h.rightDers_two_free_eq h21, neg_neg]
  exact expansion lam hW ⟨h1, hK₁⟩ ⟨h2, hK₂⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **(4) `SplitPotential.paired_through_collars`.** THE PAIRED SWEEPS AND THE COLLARS UNDER ONE
    LAW, a first test that reads links inside of every collar and a second that reads links outside.
    (i) Along every list of links inside of and in the collars, with any number of visits, every
    paired hit is zero and the covariance of the two tests is that of the remainder. (ii) This
    covariance is at most twice the size of the first test times the product of the chances of the
    crossings times the root of the variance of the second: the collars stand in the place of one of
    the two variances. -/
theorem SplitPotential.paired_through_collars (h : SplitPotential emb P p q rd ω₀)
    (hS : CollarSetting rd nb hgt n a Δ K m σ inn mid col bad ω₀ δ) {U : E}
    (hU : CollarLaw rd hgt n σ mid bad ω₀ δ (linkLaws lam p U) (termCosts q))
    {f g : (J → S) → ℝ} (hf : BddMeas f) (hg : BddMeas g) {M : ℝ} (hM : ∀ V, |f V| ≤ M)
    (hin : ReadsInside σ inn f) (hout : ReadsOutside σ inn col g) :
    (∀ H : List J, (∀ e ∈ H, ∃ s ∈ σ, e ∈ inn s ∪ col s) →
      paired lam (lawWeight emb P U) abs H f g = 0 ∧
        gibbsCov lam (lawWeight emb P U)
            (Aperanton.Measure.sweep lam (lawWeight emb P U) H f) g =
          gibbsCov lam (lawWeight emb P U) f g) ∧
      |gibbsCov lam (lawWeight emb P U) f g| ≤
        2 * M * (∏ s ∈ σ, crossChance Δ m δ (mid s).card) *
          √(gibbsCov lam (lawWeight emb P U) g g) := by
  have hΦ := bddMeas_lawPotential h U
  obtain ⟨m₀, M₀, hW⟩ := exists_weight_exp_neg hΦ
  refine ⟨fun H hH ↦ ?_, ?_⟩
  · have hgH : ∀ e ∈ H, ∀ V v, g (update V e v) = g V := fun e he V v ↦ by
      obtain ⟨s, hs, hes⟩ := hH e he
      exact hout s hs _ _ fun j hj ↦ update_of_ne (ne_of_mem_of_not_mem hes hj).symm v V
    exact ⟨paired_abs_eq_zero hW hgH, gibbsCov_sweep_of_not_read hW hf hg hgH⟩
  · obtain ⟨M', hM'⟩ := hg.2
    have e1 : ∀ k : (J → S) → ℝ, Aperanton.Measure.gibbs lam (lawWeight emb P U) k =
        costMean (linkLaws lam p U) (termCosts q) k := fun k ↦ h.potMean_eq k U
    have e2 : gibbsCov lam (lawWeight emb P U) f g =
        costMean (linkLaws lam p U) (termCosts q) (fun V ↦ f V * g V) -
          costMean (linkLaws lam p U) (termCosts q) f *
            costMean (linkLaws lam p U) (termCosts q) g := by
      have h1 : gibbsCov lam (lawWeight emb P U) f g =
          potCov (Measure.pi fun _ : J ↦ lam) (fun V ↦ P (U, emb V)) f g :=
        gibbsCov_exp_neg hΦ hf hg
      rw [h1]
      unfold potCov
      rw [h.potMean_eq, h.potMean_eq, h.potMean_eq]
    have e3 : gibbsCov lam (lawWeight emb P U) g g =
        costMean (linkLaws lam p U) (termCosts q) fun V ↦
          (g V - costMean (linkLaws lam p U) (termCosts q) g) ^ 2 := by
      unfold gibbsCov
      rw [e1, e1]
      simp_rw [sq]
    rw [e2, e3]
    exact abs_costCov_le_sqrt_of_collars hS.collars h.pos hS.dev_nonneg hS.meas_bad hS.terms
      hS.numbers hU hf.1 hg.1 hM hM' hin hout

end Bridge

end

end Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D
