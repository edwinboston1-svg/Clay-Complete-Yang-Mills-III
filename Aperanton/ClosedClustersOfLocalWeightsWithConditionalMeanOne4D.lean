/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D

/-!
# Closed clusters of local weights with mean one in every coordinate

Namespace `Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D`.

Local weights `w p` on a product of probability spaces such that every weight has integral one
in each coordinate of its support, the other coordinates fixed.

* `map_update_prod`: the map `(U, e) ↦ Function.update U i e` carries the product of the
  product measure and `ν` to the product measure.
* `integral_eq_integral_integral_update`: the integral of `H` against the product measure is
  the integral of the integral of `H (Function.update U i e)` over `e`.
* `MeanOne ν supp w`: every weight has integral one in each coordinate of its support.
* `TwiceCovered supp Q`: every coordinate of the supports of `Q` lies in at least two supports
  of plaquettes of `Q`.
* `mayerWt_eq_zero_of_single`, `mayerWt_eq_zero_of_not_twiceCovered`: the Mayer weight of a set
  of plaquettes that is not twice covered is zero.
* `two_mul_card_unionSupp_le`: a twice covered set `Q` has `2 |unionSupp Q| ≤ ∑ p ∈ Q, |supp p|`.
* `abs_activity_mayerWt_mul_pow_le`: for `ω ≥ 1` and numbers `ε p ≥ 0` that bound the Mayer
  weights, `|activity X| ω ^ (2 |X|)` is at most the activity of the numbers
  `ε p ω ^ |supp p|`.
* `sum_abs_activity_mayerWt_le_of_meanOne`, `sum_abs_conn_setZ_card_ge_le_of_meanOne`: for
  `lam ≥ 1`, `am ≥ 0`, `ω ≥ 1` with `lam exp am ≤ ω ^ 2` and
  `∑ p ∋ c, ε p (ω exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate, the sum of
  `|conn (setZ ν supp w) X|` over the sets of at least `n` coordinates through `b` is at most
  `lam am / lam ^ n`.
* `sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow`: the same with the `m`-th power means of
  `w p - 1`, when every coordinate lies in at most `m` supports.
-/

set_option autoImplicit false

namespace Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D

open MeasureTheory
open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
open Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D
open Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D
open Aperanton.MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D

noncomputable section

/-! ## Section 1. One coordinate integrated first -/

section Update

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]

omit [Fintype ι] in
theorem measurable_update_prod (i : ι) :
    Measurable fun q : (ι → E) × E ↦ Function.update q.1 i q.2 := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j = i
  · have e : (fun q : (ι → E) × E ↦ Function.update q.1 i q.2 j) = fun q ↦ q.2 := by
      funext q
      rw [hj, Function.update_self]
    rw [e]
    exact measurable_snd
  · have e : (fun q : (ι → E) × E ↦ Function.update q.1 i q.2 j) = fun q ↦ q.1 j := by
      funext q
      rw [Function.update_of_ne hj]
    rw [e]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The map `(U, e) ↦ Function.update U i e` carries the product of the product measure and
    `ν` to the product measure. -/
theorem map_update_prod (ν : Measure E) [IsProbabilityMeasure ν] (i : ι) :
    Measure.map (fun q : (ι → E) × E ↦ Function.update q.1 i q.2)
      ((Measure.pi fun _ : ι ↦ ν).prod ν) = Measure.pi fun _ : ι ↦ ν := by
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.map_apply (measurable_update_prod i) (MeasurableSet.univ_pi ht)]
  have hpre : (fun q : (ι → E) × E ↦ Function.update q.1 i q.2) ⁻¹' (Set.pi Set.univ t) =
      (Set.pi Set.univ (Function.update t i Set.univ)) ×ˢ (t i) := by
    ext ⟨U, e⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i
        · rw [hj, Function.update_self]
          exact Set.mem_univ _
        · rw [Function.update_of_ne hj]
          have h1 := h j
          rwa [Function.update_of_ne hj] at h1
      · have h1 := h i
        rwa [Function.update_self] at h1
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact h2
      · rw [Function.update_of_ne hj]
        have h3 := h1 j
        rwa [Function.update_of_ne hj] at h3
  have hprod : ∏ j, ν (Function.update t i Set.univ j) =
      ∏ j ∈ Finset.univ.erase i, ν (t j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      measure_univ, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, hprod, mul_comm,
    Finset.mul_prod_erase Finset.univ (fun j ↦ ν (t j)) (Finset.mem_univ i)]

/-- **ONE COORDINATE INTEGRATED FIRST.** The integral of `H` against the product measure is the
    integral, against the product measure, of the integral of `H (Function.update U i e)` over
    `e`. -/
theorem integral_eq_integral_integral_update (ν : Measure E) [IsProbabilityMeasure ν] (i : ι)
    {H : (ι → E) → ℝ} (hH : Measurable H)
    (hint : Integrable H (Measure.pi fun _ : ι ↦ ν)) :
    ∫ U, H U ∂(Measure.pi fun _ : ι ↦ ν) =
      ∫ U, ∫ e, H (Function.update U i e) ∂ν ∂(Measure.pi fun _ : ι ↦ ν) := by
  have hmp : MeasurePreserving (fun q : (ι → E) × E ↦ Function.update q.1 i q.2)
      ((Measure.pi fun _ : ι ↦ ν).prod ν) (Measure.pi fun _ : ι ↦ ν) :=
    ⟨measurable_update_prod i, map_update_prod ν i⟩
  have hint' : Integrable (fun q : (ι → E) × E ↦ H (Function.update q.1 i q.2))
      ((Measure.pi fun _ : ι ↦ ν).prod ν) :=
    (hmp.integrable_comp hH.aestronglyMeasurable).mpr hint
  calc ∫ U, H U ∂(Measure.pi fun _ : ι ↦ ν)
      = ∫ U, H U ∂(Measure.map (fun q : (ι → E) × E ↦ Function.update q.1 i q.2)
          ((Measure.pi fun _ : ι ↦ ν).prod ν)) := by rw [map_update_prod ν i]
    _ = ∫ q, H (Function.update q.1 i q.2) ∂((Measure.pi fun _ : ι ↦ ν).prod ν) :=
        integral_map (measurable_update_prod i).aemeasurable hH.aestronglyMeasurable
    _ = ∫ U, ∫ e, H (Function.update U i e) ∂ν ∂(Measure.pi fun _ : ι ↦ ν) :=
        integral_prod _ hint'

end Update

/-! ## Section 2. The Mayer weight of a set that is not twice covered -/

section Closed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- Every weight has integral one in each coordinate of its support, the other coordinates
    fixed. -/
def MeanOne (ν : Measure E) (supp : P → Finset ι) (w : P → (ι → E) → ℝ) : Prop :=
  ∀ p, ∀ i ∈ supp p, ∀ U : ι → E, ∫ e, w p (Function.update U i e) ∂ν = 1

/-- Every coordinate of the supports of `Q` lies in at least two supports of plaquettes of
    `Q`. -/
def TwiceCovered (supp : P → Finset ι) (Q : Finset P) : Prop :=
  ∀ i ∈ unionSupp supp Q, 2 ≤ (Q.filter fun p ↦ i ∈ supp p).card

omit [Fintype P] [DecidableEq P] in
/-- **A COORDINATE IN ONE SUPPORT ONLY.** For weights with integral one in every coordinate of
    their supports, the Mayer weight of a set `Q` of plaquettes is zero when some coordinate
    lies in the support of exactly one plaquette of `Q`. -/
theorem mayerWt_eq_zero_of_single (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (hmean : MeanOne ν supp w) {Q : Finset P} {p₀ : P} (hp₀ : p₀ ∈ Q) {i : ι}
    (hi : i ∈ supp p₀) (honly : ∀ p ∈ Q, i ∈ supp p → p = p₀) : mayerWt ν w Q = 0 := by
  classical
  unfold mayerWt
  rw [integral_eq_integral_integral_update ν i (measurable_prod_sub_one h Q)
    (integrable_prod_sub_one ν h Q)]
  have hinner : ∀ U : ι → E, ∫ e, ∏ p ∈ Q, (w p (Function.update U i e) - 1) ∂ν = 0 := by
    intro U
    have hsplit : ∀ e : E, ∏ p ∈ Q, (w p (Function.update U i e) - 1) =
        (w p₀ (Function.update U i e) - 1) * ∏ p ∈ Q.erase p₀, (w p U - 1) := by
      intro e
      rw [← Finset.mul_prod_erase Q _ hp₀]
      congr 1
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      have hnot : i ∉ supp p := fun hmem ↦ hne (honly p (Finset.mem_of_mem_erase hp) hmem)
      rw [h.dep p (Function.update U i e) U fun j hj ↦
        Function.update_of_ne (fun e' : j = i ↦ hnot (e' ▸ hj)) e U]
    obtain ⟨B, hB⟩ := h.bdd p₀
    have hint1 : Integrable (fun e : E ↦ w p₀ (Function.update U i e)) ν := by
      refine Integrable.mono' (integrable_const B)
        ((h.meas p₀).comp (measurable_update U)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun e ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (h.pos p₀ _)]
      exact hB _
    have hzero : ∫ e, (w p₀ (Function.update U i e) - 1) ∂ν = 0 := by
      rw [integral_sub hint1 (integrable_const 1), hmean p₀ i hi U]
      simp
    simp_rw [hsplit]
    rw [integral_mul_const, hzero, zero_mul]
  simp_rw [hinner]
  simp

omit [Fintype P] [DecidableEq P] in
/-- **THE MAYER WEIGHT OF A SET THAT IS NOT TWICE COVERED IS ZERO.** -/
theorem mayerWt_eq_zero_of_not_twiceCovered (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (hmean : MeanOne ν supp w) {Q : Finset P} (hQ : ¬ TwiceCovered supp Q) :
    mayerWt ν w Q = 0 := by
  classical
  unfold TwiceCovered at hQ
  obtain ⟨i, hi'⟩ := not_forall.mp hQ
  obtain ⟨hi, hlt⟩ := Classical.not_imp.mp hi'
  obtain ⟨p₀, hp₀, hip₀⟩ := mem_unionSupp.mp hi
  have hle : (Q.filter fun p ↦ i ∈ supp p).card ≤ 1 := by omega
  refine mayerWt_eq_zero_of_single ν h hmean hp₀ hip₀ fun p hp hip ↦ ?_
  exact Finset.card_le_one.mp hle p (Finset.mem_filter.mpr ⟨hp, hip⟩) p₀
    (Finset.mem_filter.mpr ⟨hp₀, hip₀⟩)

omit [Fintype ι] [Fintype P] [DecidableEq P] [MeasurableSpace E] in
/-- A twice covered set of plaquettes has at most half as many coordinates as the sum of the
    sizes of its supports. -/
theorem two_mul_card_unionSupp_le {supp : P → Finset ι} {Q : Finset P}
    (hQ : TwiceCovered supp Q) : 2 * (unionSupp supp Q).card ≤ ∑ p ∈ Q, (supp p).card := by
  have h1 : ∑ p ∈ Q, (supp p).card =
      ∑ p ∈ Q, ∑ i ∈ unionSupp supp Q, (if i ∈ supp p then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun hi ↦ ⟨subset_unionSupp hp hi, hi⟩, fun hi ↦ hi.2⟩
  rw [h1, Finset.sum_comm]
  calc 2 * (unionSupp supp Q).card = ∑ _i ∈ unionSupp supp Q, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ unionSupp supp Q, ∑ p ∈ Q, (if i ∈ supp p then 1 else 0) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact hQ i hi

end Closed

/-! ## Section 3. The activities with twice the exponent, and the tails -/

section Tails

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- **THE ACTIVITY WITH TWICE THE EXPONENT.** For weights with integral one in every coordinate
    of their supports, numbers `ε p ≥ 0` with `|mayerWt ν w Q| ≤ ∏ p ∈ Q, ε p` for every `Q`,
    and `ω ≥ 1`: `|activity X| ω ^ (2 |X|)` is at most the activity at `X` of the numbers
    `ε p ω ^ |supp p|`. -/
theorem abs_activity_mayerWt_mul_pow_le (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (hmean : MeanOne ν supp w) {ε : P → ℝ} (hε0 : ∀ p, 0 ≤ ε p)
    (hQ : ∀ Q : Finset P, |mayerWt ν w Q| ≤ prodWt ε Q) {ω : ℝ} (hω : 1 ≤ ω)
    (X : Finset ι) :
    |activity supp (mayerWt ν w) X| * ω ^ (2 * X.card) ≤
      activity supp (prodWt fun p ↦ ε p * ω ^ (supp p).card) X := by
  classical
  have hω0 : 0 ≤ ω := le_trans zero_le_one hω
  have hx0 : ∀ p, 0 ≤ ε p * ω ^ (supp p).card := fun p ↦
    mul_nonneg (hε0 p) (pow_nonneg hω0 _)
  unfold activity
  calc |∑ C ∈ clustersOf supp X, mayerWt ν w C| * ω ^ (2 * X.card)
      ≤ (∑ C ∈ clustersOf supp X, |mayerWt ν w C|) * ω ^ (2 * X.card) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hω0 _)
    _ = ∑ C ∈ clustersOf supp X, |mayerWt ν w C| * ω ^ (2 * X.card) := Finset.sum_mul _ _ _
    _ ≤ ∑ C ∈ clustersOf supp X, prodWt (fun p ↦ ε p * ω ^ (supp p).card) C := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        have hX : unionSupp supp C = X := (mem_clustersOf.mp hC).2
        by_cases hTC : TwiceCovered supp C
        · have hcard : 2 * X.card ≤ ∑ p ∈ C, (supp p).card := by
            rw [← hX]
            exact two_mul_card_unionSupp_le hTC
          have hpow : ω ^ (2 * X.card) ≤ ∏ p ∈ C, ω ^ (supp p).card := by
            rw [Finset.prod_pow_eq_pow_sum]
            exact pow_le_pow_right₀ hω hcard
          calc |mayerWt ν w C| * ω ^ (2 * X.card)
              ≤ prodWt ε C * ∏ p ∈ C, ω ^ (supp p).card :=
                mul_le_mul (hQ C) hpow (pow_nonneg hω0 _) (prodWt_nonneg hε0 C)
            _ = prodWt (fun p ↦ ε p * ω ^ (supp p).card) C := by
                unfold prodWt
                rw [Finset.prod_mul_distrib]
        · rw [mayerWt_eq_zero_of_not_twiceCovered ν h hmean hTC, abs_zero, zero_mul]
          exact prodWt_nonneg hx0 C

/-- **THE SUM OF THE ACTIVITIES THROUGH ONE COORDINATE, FOR WEIGHTS WITH MEAN ONE IN EVERY
    COORDINATE.** Supports of at least two coordinates, numbers `ε p ≥ 0` that bound the Mayer
    weights, `lam ≥ 1`, `am ≥ 0`, `ω ≥ 1` with `lam exp am ≤ ω ^ 2`, and
    `∑ p ∋ c, ε p (ω exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate `c`. -/
theorem sum_abs_activity_mayerWt_le_of_meanOne (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (h2 : ∀ p, 2 ≤ (supp p).card) (hmean : MeanOne ν supp w) {ε : P → ℝ}
    (hε0 : ∀ p, 0 ≤ ε p) (hQ : ∀ Q : Finset P, |mayerWt ν w Q| ≤ prodWt ε Q)
    {lam am ω : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am) (hω : 1 ≤ ω)
    (hlω : lam * Real.exp am ≤ ω ^ 2)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (ω * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am) (b : ι) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) *
        Real.exp (am * (X.card : ℝ)) ≤ am := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hl
  have hω0 : 0 ≤ ω := le_trans zero_le_one hω
  have hκ0 : 0 ≤ lam * am := mul_nonneg hlam0.le ham
  have hx0 : ∀ p, 0 ≤ ε p * ω ^ (supp p).card := fun p ↦
    mul_nonneg (hε0 p) (pow_nonneg hω0 _)
  have hκ' : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      (ε p * ω ^ (supp p).card) * (1 * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am := by
    intro c
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)) (hκ c)
    rw [one_mul, mul_pow, mul_assoc]
  have hmain := sum_activity_prodWt_mul_pow_le h2 hx0 (le_refl (1 : ℝ)) hκ0 hκ' b
  have hterm : ∀ X ∈ (Finset.univ : Finset (Finset ι)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ)) ≤
        lam⁻¹ * (activity supp (prodWt fun p ↦ ε p * ω ^ (supp p).card) X *
          1 ^ X.card) := by
    intro X hX
    have hc : 2 ≤ X.card := (Finset.mem_filter.mp hX).2.1
    have hlampow : lam ^ X.card = lam * lam ^ (X.card - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hle : lam ^ X.card * Real.exp (am * (X.card : ℝ)) ≤ ω ^ (2 * X.card) := by
      have e1 : lam ^ X.card * Real.exp (am * (X.card : ℝ)) =
          (lam * Real.exp am) ^ X.card := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm (X.card : ℝ) am]
      rw [e1, pow_mul]
      exact pow_le_pow_left₀ (mul_nonneg hlam0.le (Real.exp_pos _).le) hlω _
    have hact := abs_activity_mayerWt_mul_pow_le ν h hmean hε0 hQ hω X
    have habs0 : 0 ≤ |activity supp (mayerWt ν w) X| := abs_nonneg _
    calc |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))
        = lam⁻¹ * (|activity supp (mayerWt ν w) X| *
            (lam ^ X.card * Real.exp (am * (X.card : ℝ)))) := by
          rw [hlampow]
          field_simp
      _ ≤ lam⁻¹ * (|activity supp (mayerWt ν w) X| * ω ^ (2 * X.card)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle habs0)
            (inv_nonneg.mpr hlam0.le)
      _ ≤ lam⁻¹ * (activity supp (prodWt fun p ↦ ε p * ω ^ (supp p).card) X * 1 ^ X.card) := by
          rw [one_pow, mul_one]
          exact mul_le_mul_of_nonneg_left hact (inv_nonneg.mpr hlam0.le)
  calc ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))
      ≤ ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
          lam⁻¹ * (activity supp (prodWt fun p ↦ ε p * ω ^ (supp p).card) X * 1 ^ X.card) :=
        Finset.sum_le_sum hterm
    _ = lam⁻¹ * ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter
          (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
          activity supp (prodWt fun p ↦ ε p * ω ^ (supp p).card) X * 1 ^ X.card :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ lam⁻¹ * (lam * am) := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hlam0.le)
    _ = am := by field_simp

omit [DecidableEq P] in
/-- **THE TAILS OF THE CONNECTED COEFFICIENTS, FOR WEIGHTS WITH MEAN ONE IN EVERY
    COORDINATE.** Under the hypotheses of `sum_abs_activity_mayerWt_le_of_meanOne`, the sum of
    `|conn (setZ ν supp w) X|` over the sets of at least `n` coordinates through `b` is at most
    `lam am / lam ^ n`. -/
theorem sum_abs_conn_setZ_card_ge_le_of_meanOne (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (h2 : ∀ p, 2 ≤ (supp p).card) (hmean : MeanOne ν supp w) {ε : P → ℝ}
    (hε0 : ∀ p, 0 ≤ ε p) (hQ : ∀ Q : Finset P, |mayerWt ν w Q| ≤ ∏ p ∈ Q, ε p)
    {lam am ω : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am) (hω : 1 ≤ ω)
    (hlω : lam * Real.exp am ≤ ω ^ 2)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (ω * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am)
    (b : ι) (n : ℕ) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ b ∈ X ∧ n ≤ X.card),
      |conn (setZ ν supp w) X| ≤ lam * am / lam ^ n := by
  classical
  have htail := sum_abs_conn_card_ge_le (ζ := setZ ν supp w)
    (K := activity supp (mayerWt ν w)) hl ham (h.setZ_empty ν)
    (fun T b _ ↦ setZ_rec ν h h2 T b)
    (sum_abs_activity_mayerWt_le_of_meanOne ν h h2 hmean hε0 (fun Q ↦ hQ Q) hl ham hω hlω hκ)
    (S := Finset.univ) (Finset.mem_univ b) n
  rwa [Finset.powerset_univ] at htail

omit [DecidableEq P] in
/-- **THE TAILS OF THE CONNECTED COEFFICIENTS FROM THE MEAN POWERS, FOR WEIGHTS WITH MEAN ONE IN
    EVERY COORDINATE.** Every coordinate in at most `m` supports, `m > 0`, and
    `∑ p ∋ c, meanPow ν w m p (ω exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate. -/
theorem sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow (ν : Measure E)
    [IsProbabilityMeasure ν] {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) (h2 : ∀ p, 2 ≤ (supp p).card) (hmean : MeanOne ν supp w)
    {m : ℕ} (hm : 0 < m)
    (hcov : ∀ i : ι, (Finset.univ.filter (fun p ↦ i ∈ supp p)).card ≤ m)
    {lam am ω : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am) (hω : 1 ≤ ω)
    (hlω : lam * Real.exp am ≤ ω ^ 2)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      meanPow ν w m p * (ω * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am)
    (b : ι) (n : ℕ) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ b ∈ X ∧ n ≤ X.card),
      |conn (setZ ν supp w) X| ≤ lam * am / lam ^ n :=
  sum_abs_conn_setZ_card_ge_le_of_meanOne ν h h2 hmean (meanPow_nonneg ν w m)
    (abs_mayerWt_le_prod_meanPow ν h hm hcov) hl ham hω hlω hκ b n

end Tails

end

end Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
