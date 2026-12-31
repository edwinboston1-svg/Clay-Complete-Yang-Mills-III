/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D

/-!
# The covariance and the fourth cumulant of functions of weakly coupled clusters

Namespace `Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D`.

## What it binds

The mean and the fourth cumulant of functions under the weight `exp (-Φ)` (`potMean`, root 2680;
`potCumFour`, root 2694). Everything else is of this module.

## What it holds

1. WORDS AND ENDS (`endSet`, `endWord`, `endWord_ne`, `card_endSet_le`, `prod_endWord`): a coupling
   of clusters is a sum of terms, a power of it a sum of words of terms; a term has at a cluster a
   number of ends. `Unseen`: a function of one cluster whose integral against every word with fewer
   than `t` ends there is zero; `unseen_of_words`: it is enough to look at the words of fewer than
   `t` terms that all have an end there.
2. THE EXPANSION (`coupling`, `prod_mul_coupling_pow`, `measurable_coupling`, `integrable_mul_word`,
   `integral_prod_mul_coupling_pow`): under a product of laws the mean of a product of functions of
   the clusters times a power of the coupling is the sum over the words of the products of ONE
   INTEGRAL FOR EACH CLUSTER.
3. THE EXPONENTIAL IN ORDERS (`taylor_factor_le`, `integrable_mul_small_pow`,
   `integrable_mul_small_exp`, `abs_integral_mul_exp_sub_le`, `abs_integral_sub_tilt_le`), and ONE
   CLUSTER IN A SMALL FIELD (`abs_mean_in_field_sub_le`): the mean of a function that does not see
   the field at the first order is `c₀ / 2` times its integral against the square of the field,
   within `2 |c₀| ε³ + 3 η` times the integral of its modulus.
4. A LAW THAT IS NEARLY A PRODUCT (`LowOrder`, `lowOrder_of_ends`, `lowOrder_of_one`, `NearFun`,
   `NearLegs`, `NearTilt`, `onSet`, `onSet_of_mem`, `onSet_of_not_mem`, `onSet_off`, `onSet_meas`,
   `onSet_int`, `onSet_size`, `onSet_product`, `orderTerm`, `abs_orderTerm_le`,
   `abs_integral_exp_sub_orderTerm_le`, `abs_integral_tilt_sub_orderTerm_le`, `orderTerm_empty`,
   `abs_number_sub_one_le`): under a density that is `c₀ exp` of the coupling within a relative
   error `η` on the near sets, the mean of a product of functions of the clusters of a set `S` is
   `c₀` times THE FIRST ORDER THAT IS SEEN: the smallest number `K` of terms that can give every
   cluster of `S` as many ends as its function needs.
5. THE CUMULANTS (`rawCumFour`, `potCumFour_eq_rawCumFour`, `abs_mul_le_of_abs_le`,
   `sizes_of_means`, `abs_pair_product_sub_le`, `abs_rawCumFour_sub_le`, `ClusterLaw`,
   `ClusterLaw.lowOrder`, `ClusterLaw.abs_mean_sub_le`): for functions that see neither the number
   one nor single legs, `ClusterLaw.abs_cov_sub_le`: THE COVARIANCE OF TWO IS THE TERM OF THE
   SECOND ORDER within `50 (ε³ + 3 η + σ)`; `ClusterLaw.abs_cumFour_sub_le`: THE FOURTH CUMULANT OF
   FOUR IS THE TERM OF THE FOURTH ORDER LESS THE THREE PRODUCTS OF PAIRS within
   `11000 (ε⁵ + 3 η + σ)`.

## From which hypotheses

A finite set of clusters and a finite set of terms; for every cluster any measurable space and any
probability law that lives on its near set: the laws of the clusters may be those of an interacting
field, each cluster alone. The functions are measurable with an integrable modulus; nothing is
asked of their derivatives. In 5 four clusters, a coupling at most `ε ≤ 1 / 8` on the near sets
whose terms have at most one leg at a cluster and two in all, `3 η + σ ≤ 1 / 2`, and functions
whose moduli have integrals at most one.

## The constants at the values the hypotheses force

For four places at the distance `D` in units of a level of sharpness `κ` the coupling is the second
derivative of the potential between two places, of the order `D⁻⁴`, times two fields of the order
one up to powers of `log κ`; so `ε` is `D⁻⁴` up to such powers, the term of the fourth order is of
the order `D⁻¹⁶` and the error `11000 ε⁵` of the order `D⁻²⁰` up to such powers: for `D` a power of
`log κ` above them it is the smaller one. `η`, the third derivatives of the potential times three
fields, is `κ⁻¹ᐟ²` up to powers of `log κ`, and `σ` the mean of the rough fields. The number
`11000` is above `10652 = 8 + 4 · 36 + 3 · 44 + 12 · 216 + 6 · 1296`, the errors of the fifteen
products of the cumulant, and `8256` in front of `3 η + σ`.

## The controls

`ε = 0`: the clusters are independent; the terms of the second and the fourth order are zero and so
are the bounds, up to `3 η + σ`. Two standard Gaussian variables with the covariance `t` and the
functions `x² - 1`: the coupling is `t x y` at the first order in `t`, the term of the second order
is `t² / 2 · 2 · 2 = 2 t²`, the covariance of the two squares. A function that also does not see two
legs has no term of the second or fourth order.

## The row

Root 2795 holds the pairings and the cumulants of functions that are quadratic in currents with a
linear equation of motion, root 2796 the derivatives of the mean of a smooth function. Here the
functions are any measurable ones, and what is asked is asked of the law between the clusters.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube fields: at a level of the ladder the block of
a cube field is some function of the field near its place, and by 5 it enters at far places through
its integrals against two legs alone; the error is one order below the term, whatever the form of
the function near its own place. By 3 the same integrals are what a step over several levels
carries on: one cluster in the small field of a coarser level.

## The names it supplies

`endSet`; `endWord`; `endWord_ne`; `card_endSet_le`; `prod_endWord`; `Unseen`; `unseen_of_words`;
`coupling`; `prod_mul_coupling_pow`; `measurable_coupling`; `integrable_mul_word`;
`integral_prod_mul_coupling_pow`; `taylor_factor_le`; `integrable_mul_small_pow`;
`integrable_mul_small_exp`; `abs_integral_mul_exp_sub_le`; `abs_integral_sub_tilt_le`;
`abs_mean_in_field_sub_le`; `LowOrder`; `lowOrder_of_ends`; `lowOrder_of_one`; `NearFun`;
`NearLegs`; `NearTilt`; `onSet`; `onSet_of_mem`; `onSet_of_not_mem`; `onSet_off`; `onSet_meas`;
`onSet_int`; `onSet_size`; `onSet_product`; `orderTerm`; `abs_orderTerm_le`;
`abs_integral_exp_sub_orderTerm_le`; `abs_integral_tilt_sub_orderTerm_le`; `orderTerm_empty`;
`abs_number_sub_one_le`; `rawCumFour`; `potCumFour_eq_rawCumFour`; `abs_mul_le_of_abs_le`;
`sizes_of_means`; `abs_pair_product_sub_le`; `abs_rawCumFour_sub_le`; `ClusterLaw`;
`ClusterLaw.lowOrder`; `ClusterLaw.abs_mean_sub_le`; `ClusterLaw.abs_cov_sub_le`;
`ClusterLaw.abs_cumFour_sub_le`.

## The domain of the statement

1 to 4: every finite set of clusters, every finite set of terms, every measurable space and every
probability law of a cluster. 5: four clusters; the pairs are the pairs among them.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D

open MeasureTheory
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D (potMean)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (potCumFour)

noncomputable section

/-! ## Section 1. Words of terms, and the functions that do not see short words -/

section Words

variable {T : Type*} {k : ℕ}

/-- **(1) `endSet`.** The places of a word whose term has an end at one cluster: `d τ` is the
    number of the ends of the term `τ` there. -/
def endSet (d : T → ℕ) (s : Fin k → T) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ d (s j) ≠ 0

/-- **(1) `endWord`.** The word of the terms that have an end at the cluster. -/
def endWord (d : T → ℕ) (s : Fin k → T) (i : Fin (endSet d s).card) : T :=
  s ((endSet d s).equivFin.symm i)

theorem endWord_ne (d : T → ℕ) (s : Fin k → T) (i : Fin (endSet d s).card) :
    d (endWord d s i) ≠ 0 :=
  (Finset.mem_filter.mp ((endSet d s).equivFin.symm i).2).2

theorem card_endSet_le (d : T → ℕ) (s : Fin k → T) : (endSet d s).card ≤ ∑ j, d (s j) := by
  calc (endSet d s).card = ∑ _j ∈ endSet d s, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ j ∈ endSet d s, d (s j) := Finset.sum_le_sum fun j hj ↦
      Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j, d (s j) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Where the terms without an end at the cluster are the number one, the product of a word is the
    product of its terms with an end. -/
theorem prod_endWord {d : T → ℕ} (s : Fin k → T) {g : T → ℝ} (hg : ∀ τ, d τ = 0 → g τ = 1) :
    ∏ i, g (endWord d s i) = ∏ j, g (s j) := by
  have e1 : ∏ i, g (endWord d s i) = ∏ j : endSet d s, g (s j) :=
    Equiv.prod_comp (endSet d s).equivFin.symm fun j : endSet d s ↦ g (s j)
  rw [e1, Finset.prod_coe_sort (endSet d s) fun j ↦ g (s j)]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ hg _ ?_
  by_contra h
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

variable {Y : Type*} [MeasurableSpace Y]

/-- **(1) `Unseen`.** A FUNCTION THAT DOES NOT SEE SHORT WORDS: its integral against the product of
    the legs `l τ` of a word is zero for every word with fewer than `t` ends at the cluster. -/
def Unseen (ν : Measure Y) (l : T → Y → ℝ) (d : T → ℕ) (t : ℕ) (Z : Y → ℝ) : Prop :=
  ∀ (k : ℕ) (s : Fin k → T), ∑ j, d (s j) < t → ∫ y, Z y * ∏ j, l (s j) y ∂ν = 0

/-- **(1) `unseen_of_words`.** Where the legs of the terms without an end are the number one, it is
    enough to look at the words of fewer than `t` terms that all have an end at the cluster. -/
theorem unseen_of_words {ν : Measure Y} {l : T → Y → ℝ} {d : T → ℕ} {t : ℕ} {Z : Y → ℝ}
    (h1 : ∀ τ y, Z y ≠ 0 → d τ = 0 → l τ y = 1)
    (h : ∀ (k : ℕ) (s : Fin k → T), k < t → (∀ j, d (s j) ≠ 0) →
      ∫ y, Z y * ∏ j, l (s j) y ∂ν = 0) : Unseen ν l d t Z := by
  intro k s hs
  refine Eq.trans ?_ (h _ (endWord d s) ((card_endSet_le d s).trans_lt hs) (endWord_ne d s))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hZ : Z y = 0
  · simp only [hZ, zero_mul]
  · exact congrArg (Z y * ·) (prod_endWord (d := d) s fun τ hτ ↦ h1 τ y hZ hτ).symm

end Words

/-! ## Section 2. A coupling of clusters through products of legs -/

section Coupling

variable {ι T : Type*} [Fintype ι] [Fintype T] {X : ι → Type*}

/-- **(2) `coupling`.** A COUPLING THROUGH LEGS: the sum over the terms `τ` of the products over
    the clusters `i` of one function `e τ i` of the field of the cluster, its leg. -/
def coupling (e : T → ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∑ τ, ∏ i, e τ i (x i)

/-- **(2) `prod_mul_coupling_pow`.** A product of functions of the clusters times a power of the
    coupling is a sum over the words of products over the clusters. -/
theorem prod_mul_coupling_pow (e : T → ∀ i, X i → ℝ) (Z : ∀ i, X i → ℝ) (k : ℕ)
    (x : ∀ i, X i) :
    (∏ i, Z i (x i)) * coupling e x ^ k =
      ∑ s : Fin k → T, ∏ i, (Z i (x i) * ∏ j, e (s j) i (x i)) := by
  unfold coupling
  rw [Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]

variable [∀ i, MeasurableSpace (X i)]

theorem measurable_coupling {e : T → ∀ i, X i → ℝ} (he : ∀ τ i, Measurable (e τ i)) :
    Measurable (coupling e) :=
  Finset.measurable_fun_sum _ fun τ _ ↦ Finset.measurable_fun_prod _ fun i _ ↦
    (he τ i).comp (measurable_pi_apply i)

/-- An integrable function times a word of legs that are bounded where it is not zero is
    integrable. -/
theorem integrable_mul_word {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {Z : Y → ℝ}
    (hZ : Integrable Z ν) {k : ℕ} {g : Fin k → Y → ℝ} (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (hB : ∀ j y, Z y ≠ 0 → |g j y| ≤ B) : Integrable (fun y ↦ Z y * ∏ j, g j y) ν := by
  refine Integrable.mono' (hZ.abs.mul_const (B ^ k)) (hZ.aestronglyMeasurable.mul
    (Finset.measurable_fun_prod _ fun j _ ↦ hg j).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  change ‖Z y * ∏ j, g j y‖ ≤ |Z y| * B ^ k
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  by_cases h : Z y = 0
  · rw [h, abs_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ∏ j, |g j y| ≤ ∏ _j : Fin k, B :=
          Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ hB j y h
      _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **(2) `integral_prod_mul_coupling_pow`.** THE EXPANSION IN WORDS: under a product of laws the
    mean of a product of functions of the clusters times the `k`-th power of the coupling is the
    sum over the words of `k` terms of the products of ONE INTEGRAL FOR EACH CLUSTER. -/
theorem integral_prod_mul_coupling_pow {ν : ∀ i, Measure (X i)} [∀ i, SigmaFinite (ν i)]
    {e : T → ∀ i, X i → ℝ} (he : ∀ τ i, Measurable (e τ i)) {Z : ∀ i, X i → ℝ}
    (hZ : ∀ i, Integrable (Z i) (ν i)) {B : ℝ} (hB : ∀ τ i y, Z i y ≠ 0 → |e τ i y| ≤ B) (k : ℕ) :
    ∫ x, (∏ i, Z i (x i)) * coupling e x ^ k ∂Measure.pi ν =
      ∑ s : Fin k → T, ∏ i, ∫ y, Z i y * ∏ j, e (s j) i y ∂ν i := by
  have hi : ∀ (s : Fin k → T) (i : ι), Integrable (fun y ↦ Z i y * ∏ j, e (s j) i y) (ν i) :=
    fun s i ↦ integrable_mul_word (hZ i) (fun j ↦ he (s j) i) fun j y h ↦ hB (s j) i y h
  have hp : ∀ s : Fin k → T,
      Integrable (fun x : ∀ i, X i ↦ ∏ i, (Z i (x i) * ∏ j, e (s j) i (x i))) (Measure.pi ν) :=
    fun s ↦ Integrable.fintype_prod_dep (hi s)
  have h1 : ∫ x, (∏ i, Z i (x i)) * coupling e x ^ k ∂Measure.pi ν =
      ∫ x, ∑ s : Fin k → T, ∏ i, (Z i (x i) * ∏ j, e (s j) i (x i)) ∂Measure.pi ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ prod_mul_coupling_pow e Z k x)
  rw [h1, integral_finsetSum _ fun s _ ↦ hp s]
  exact Finset.sum_congr rfl fun s _ ↦
    integral_fintype_prod_eq_prod fun i y ↦ Z i y * ∏ j, e (s j) i y

end Coupling

/-! ## Section 3. The orders of a mean under the exponential of a small function -/

section Taylor

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ C F : Ω → ℝ} {ε c₀ η : ℝ}

theorem taylor_factor_le {K : ℕ} (hK : 0 < K) :
    ((K.succ : ℕ) : ℝ) / ((K.factorial : ℝ) * K) ≤ 2 := by
  have h1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have h2 : (1 : ℝ) ≤ K.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos K)
  have h3 : (K : ℝ) ≤ K.factorial * K := le_mul_of_one_le_left (by linarith) h2
  rw [div_le_iff₀ (by linarith), Nat.cast_succ]
  linarith

theorem integrable_mul_small_pow (hΦ : Integrable Φ μ) (hC : Measurable C) (hε : ε ≤ 1)
    (hCε : ∀ x, Φ x ≠ 0 → |C x| ≤ ε) (k : ℕ) : Integrable (fun x ↦ Φ x * C x ^ k) μ := by
  refine Integrable.mono' hΦ.abs
    (hΦ.aestronglyMeasurable.mul (hC.pow_const k).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖Φ x * C x ^ k‖ ≤ |Φ x|
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  by_cases h : Φ x = 0
  · rw [h, abs_zero, zero_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) ((hCε x h).trans hε))

theorem integrable_mul_small_exp (hΦ : Integrable Φ μ) (hC : Measurable C) (hε : ε ≤ 1)
    (hCε : ∀ x, Φ x ≠ 0 → |C x| ≤ ε) : Integrable (fun x ↦ Φ x * Real.exp (C x)) μ := by
  refine Integrable.mono' (hΦ.abs.mul_const (Real.exp 1))
    (hΦ.aestronglyMeasurable.mul hC.exp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖Φ x * Real.exp (C x)‖ ≤ |Φ x| * Real.exp 1
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  by_cases h : Φ x = 0
  · rw [h, abs_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hCε x h).trans hε))) (abs_nonneg _)

/-- **(3) `abs_integral_mul_exp_sub_le`.** THE EXPONENTIAL IN ORDERS: for an integrable function
    `Φ` and a function `C` at most `ε ≤ 1` where `Φ` is not zero, the integral of `Φ exp C` is the
    sum of its orders below `K` within `2 ε ^ K` times the integral of `|Φ|`. -/
theorem abs_integral_mul_exp_sub_le (hΦ : Integrable Φ μ) (hC : Measurable C) (hε : ε ≤ 1)
    (hCε : ∀ x, Φ x ≠ 0 → |C x| ≤ ε) {K : ℕ} (hK : 0 < K) :
    |∫ x, Φ x * Real.exp (C x) ∂μ -
        ∑ k ∈ Finset.range K, (∫ x, Φ x * C x ^ k ∂μ) / k.factorial| ≤
      2 * ε ^ K * ∫ x, |Φ x| ∂μ := by
  have hpow := integrable_mul_small_pow hΦ hC hε hCε
  have e1 : ∑ k ∈ Finset.range K, (∫ x, Φ x * C x ^ k ∂μ) / k.factorial =
      ∫ x, ∑ k ∈ Finset.range K, Φ x * C x ^ k / k.factorial ∂μ := by
    rw [integral_finsetSum _ fun k _ ↦ (hpow k).div_const (k.factorial : ℝ)]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_div _ _).symm
  rw [e1, ← integral_sub (integrable_mul_small_exp hΦ hC hε hCε) (integrable_finsetSum _
    fun k _ ↦ (hpow k).div_const (k.factorial : ℝ)), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hΦ.abs.const_mul (2 * ε ^ K))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖Φ x * Real.exp (C x) - ∑ k ∈ Finset.range K, Φ x * C x ^ k / k.factorial‖ ≤
    2 * ε ^ K * |Φ x|
  have e2 : Φ x * Real.exp (C x) - ∑ k ∈ Finset.range K, Φ x * C x ^ k / k.factorial =
      Φ x * (Real.exp (C x) - ∑ k ∈ Finset.range K, C x ^ k / k.factorial) := by
    rw [mul_sub, Finset.mul_sum]
    exact congrArg (fun z ↦ Φ x * Real.exp (C x) - z)
      (Finset.sum_congr rfl fun k _ ↦ mul_div_assoc _ _ _)
  rw [e2, Real.norm_eq_abs, abs_mul]
  by_cases h : Φ x = 0
  · rw [h, abs_zero, zero_mul, mul_zero]
  · have h1 := Real.exp_bound ((hCε x h).trans hε) hK
    have h2 : |C x| ^ K * (((K.succ : ℕ) : ℝ) / ((K.factorial : ℝ) * K)) ≤ ε ^ K * 2 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hCε x h) K) (taylor_factor_le hK)
        (by positivity) (pow_nonneg ((abs_nonneg _).trans (hCε x h)) K)
    calc |Φ x| * |Real.exp (C x) - ∑ k ∈ Finset.range K, C x ^ k / k.factorial| ≤
          |Φ x| * (ε ^ K * 2) := mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      _ = 2 * ε ^ K * |Φ x| := by ring

/-- **(3) `abs_integral_sub_tilt_le`.** A function `F` that is `c₀ Φ exp C` within `η |Φ| exp C` at
    every point has the integral of `c₀ Φ exp C` within `3 η` times the integral of `|Φ|`. -/
theorem abs_integral_sub_tilt_le (hΦm : Measurable Φ) (hΦ : Integrable Φ μ) (hC : Measurable C)
    (hF : Measurable F) (hη : 0 ≤ η) (hε : ε ≤ 1) (hCε : ∀ x, Φ x ≠ 0 → |C x| ≤ ε)
    (h : ∀ x, |F x - c₀ * (Φ x * Real.exp (C x))| ≤ η * (|Φ x| * Real.exp (C x))) :
    |∫ x, F x ∂μ - c₀ * ∫ x, Φ x * Real.exp (C x) ∂μ| ≤ 3 * η * ∫ x, |Φ x| ∂μ := by
  have pw : ∀ x, ‖F x - c₀ * (Φ x * Real.exp (C x))‖ ≤ 3 * η * |Φ x| := fun x ↦ by
    rw [Real.norm_eq_abs]
    refine (h x).trans ?_
    by_cases h0 : Φ x = 0
    · rw [h0, abs_zero, zero_mul, mul_zero, mul_zero]
    · have h1 : Real.exp (C x) ≤ 3 :=
        (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hCε x h0).trans hε))).trans
          (Real.exp_one_lt_d9.le.trans (by norm_num))
      calc η * (|Φ x| * Real.exp (C x)) ≤ η * (|Φ x| * 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hη
        _ = 3 * η * |Φ x| := by ring
  have iexp : Integrable (fun x ↦ c₀ * (Φ x * Real.exp (C x))) μ :=
    (integrable_mul_small_exp hΦ hC hε hCε).const_mul c₀
  have ig : Integrable (fun x ↦ F x - c₀ * (Φ x * Real.exp (C x))) μ :=
    Integrable.mono' (hΦ.abs.const_mul (3 * η))
      (hF.sub ((hΦm.mul hC.exp).const_mul c₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall pw)
  have iF : Integrable F μ := (ig.add iexp).congr
    (Filter.Eventually.of_forall fun x ↦ sub_add_cancel (F x) (c₀ * (Φ x * Real.exp (C x))))
  rw [← integral_const_mul, ← integral_sub iF iexp, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hΦ.abs.const_mul (3 * η)) (Filter.Eventually.of_forall pw)

/-- **(3) `abs_mean_in_field_sub_le`.** ONE CLUSTER IN A SMALL FIELD: a function with the mean zero
    that does not see the field `E` at the first order has under a density `c₀ exp E`, known within
    `η exp E` where the function lives, the mean `c₀ / 2` times its integral against the square of
    the field, within `2 |c₀| ε³ + 3 η` times the integral of its modulus. -/
theorem abs_mean_in_field_sub_le (hΦm : Measurable Φ) (hΦ : Integrable Φ μ)
    (hC : Measurable C) {w : Ω → ℝ} (hw : Measurable w) (hη : 0 ≤ η) (hε : ε ≤ 1)
    (hCε : ∀ x, Φ x ≠ 0 → |C x| ≤ ε)
    (h : ∀ x, Φ x ≠ 0 → |w x - c₀ * Real.exp (C x)| ≤ η * Real.exp (C x))
    (h0 : ∫ x, Φ x ∂μ = 0) (h1 : ∫ x, Φ x * C x ∂μ = 0) :
    |∫ x, Φ x * w x ∂μ - c₀ * ((∫ x, Φ x * C x ^ 2 ∂μ) / 2)| ≤
      (2 * |c₀| * ε ^ 3 + 3 * η) * ∫ x, |Φ x| ∂μ := by
  have k1 := abs_integral_mul_exp_sub_le hΦ hC hε hCε (K := 3) (by norm_num)
  have e : ∑ k ∈ Finset.range 3, (∫ x, Φ x * C x ^ k ∂μ) / k.factorial =
      (∫ x, Φ x * C x ^ 2 ∂μ) / 2 := by
    simp [Finset.sum_range_succ, h0, h1, Nat.factorial_two]
  rw [e] at k1
  have k2 := abs_integral_sub_tilt_le (c₀ := c₀) (F := fun x ↦ Φ x * w x) hΦm hΦ hC (hΦm.mul hw) hη
    hε hCε fun x ↦ by
      by_cases hx : Φ x = 0
      · rw [hx, zero_mul, zero_mul, mul_zero, sub_zero, abs_zero, zero_mul, mul_zero]
      · have e2 : Φ x * w x - c₀ * (Φ x * Real.exp (C x)) =
            Φ x * (w x - c₀ * Real.exp (C x)) := by ring
        rw [e2, abs_mul]
        calc |Φ x| * |w x - c₀ * Real.exp (C x)| ≤ |Φ x| * (η * Real.exp (C x)) :=
              mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)
          _ = η * (|Φ x| * Real.exp (C x)) := by ring
  have k3 : |c₀ * ∫ x, Φ x * Real.exp (C x) ∂μ - c₀ * ((∫ x, Φ x * C x ^ 2 ∂μ) / 2)| ≤
      |c₀| * (2 * ε ^ 3 * ∫ x, |Φ x| ∂μ) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
  refine (abs_sub_le _ _ _).trans ((add_le_add k2 k3).trans (le_of_eq ?_))
  ring

end Taylor

/-! ## Section 4. Clusters near their centres, and a law that is nearly a product -/

section Count

variable {ι T : Type*}

/-- **(4) `LowOrder`.** Every word of fewer than `K` terms leaves a cluster of `S` with fewer ends
    than its number `t i`. -/
def LowOrder (d : T → ι → ℕ) (t : ι → ℕ) (S : Finset ι) (K : ℕ) : Prop :=
  ∀ k < K, ∀ s : Fin k → T, ∃ i ∈ S, ∑ j, d (s j) i < t i

/-- **(4) `lowOrder_of_ends`.** THE COUNT OF THE ENDS: where every term has at most `q` ends in
    all, a word of `k` terms with `q k` below the sum of the numbers `t i` leaves one. -/
theorem lowOrder_of_ends [Fintype ι] {d : T → ι → ℕ} {t : ι → ℕ} {S : Finset ι} {q K : ℕ}
    (hd : ∀ τ, ∑ i, d τ i ≤ q) (hK : ∀ k < K, q * k < ∑ i ∈ S, t i) : LowOrder d t S K := by
  intro k hk s
  by_contra h
  push Not at h
  have h1 : ∑ i ∈ S, t i ≤ ∑ i ∈ S, ∑ j, d (s j) i := Finset.sum_le_sum h
  have h2 : ∑ i ∈ S, ∑ j, d (s j) i ≤ q * k := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i ∈ S, d (s j) i ≤ ∑ _j : Fin k, q := Finset.sum_le_sum fun j _ ↦
          (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans (hd (s j))
      _ = q * k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact absurd (h1.trans h2) (not_le.mpr (hK k hk))

/-- **(4) `lowOrder_of_one`.** Where every term has at most one end at every cluster, a word of
    fewer terms than the number of one cluster of `S` leaves that cluster. -/
theorem lowOrder_of_one {d : T → ι → ℕ} {t : ι → ℕ} {S : Finset ι} {K : ℕ}
    (hd : ∀ τ i, d τ i ≤ 1) {i : ι} (hi : i ∈ S) (hK : K ≤ t i) : LowOrder d t S K := by
  intro k hk s
  refine ⟨i, hi, lt_of_le_of_lt ?_ (hk.trans_le hK)⟩
  calc ∑ j, d (s j) i ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ ↦ hd (s j) i
    _ = k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **(4) `NearFun`.** A FUNCTION OF ONE CLUSTER on its near set, of integral of the modulus at
    most one, that does not see the words with fewer than `t` ends at the cluster. -/
structure NearFun {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (N : Set Y) (l : T → Y → ℝ)
    (d : T → ℕ) (t : ℕ) (Z : Y → ℝ) : Prop where
  /-- it is measurable -/
  meas : Measurable Z
  /-- it is integrable -/
  int : Integrable Z ν
  /-- it is zero off the near set -/
  off : ∀ y, y ∉ N → Z y = 0
  /-- it does not see short words -/
  unseen : Unseen ν l d t Z
  /-- its size -/
  size : ∫ y, |Z y| ∂ν ≤ 1

end Count

section Law

variable {ι T : Type*} [Fintype ι] [Fintype T] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **(4) `NearLegs`.** THE NEAR SETS AND THE LEGS: the laws `ν i` of the clusters live on the near
    sets `N i`; there the legs are bounded and the coupling is at most `ε`. -/
structure NearLegs (ν : ∀ i, Measure (X i)) (N : ∀ i, Set (X i)) (e : T → ∀ i, X i → ℝ)
    (ε : ℝ) : Prop where
  /-- the near sets are measurable -/
  near_meas : ∀ i, MeasurableSet (N i)
  /-- the laws live on them -/
  full : ∀ i, (ν i).real (N i) = 1
  /-- the legs are measurable -/
  leg_meas : ∀ τ i, Measurable (e τ i)
  /-- the legs are bounded there -/
  leg_bdd : ∃ B : ℝ, ∀ τ i, ∀ y ∈ N i, |e τ i y| ≤ B
  /-- the coupling is small there -/
  small : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) → |coupling e x| ≤ ε

/-- **(4) `NearTilt`.** A DENSITY THAT IS THE EXPONENTIAL OF THE COUPLING up to a relative error:
    `w` is `c₀ exp` of the coupling within `η exp` of it on the product of the near sets, and zero
    elsewhere. -/
structure NearTilt (N : ∀ i, Set (X i)) (e : T → ∀ i, X i → ℝ) (c₀ η : ℝ)
    (w : (∀ i, X i) → ℝ) : Prop where
  /-- the density is measurable -/
  meas : Measurable w
  /-- it is zero off the near sets -/
  off : ∀ x : ∀ i, X i, (∃ i, x i ∉ N i) → w x = 0
  /-- it is the exponential on them -/
  near : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) →
    |w x - c₀ * Real.exp (coupling e x)| ≤ η * Real.exp (coupling e x)

end Law

section Near

variable {ι T : Type*} {X : ι → Type*} [DecidableEq ι]

/-- **(4) `onSet`.** The functions of the clusters of `S`, and the number one on the near set for
    the other clusters. -/
def onSet (N : ∀ i, Set (X i)) (S : Finset ι) (Z : ∀ i, X i → ℝ) (i : ι) : X i → ℝ :=
  if i ∈ S then Z i else (N i).indicator 1

variable {N : ∀ i, Set (X i)} {S : Finset ι} {Z : ∀ i, X i → ℝ}

theorem onSet_of_mem {i : ι} (hi : i ∈ S) : onSet N S Z i = Z i := ite_eq_left hi

theorem onSet_of_not_mem {i : ι} (hi : i ∉ S) : onSet N S Z i = (N i).indicator 1 :=
  ite_eq_right hi

variable [∀ i, MeasurableSpace (X i)] {ν : ∀ i, Measure (X i)} {e : T → ∀ i, X i → ℝ}
  {d : T → ι → ℕ} {t : ι → ℕ}

theorem onSet_off (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i))
    {i : ι} {y : X i} (hy : y ∉ N i) : onSet N S Z i y = 0 := by
  by_cases hi : i ∈ S
  · rw [onSet_of_mem hi]
    exact (HZ i hi).off y hy
  · rw [onSet_of_not_mem hi]
    exact Set.indicator_of_notMem hy _

theorem onSet_meas (hN : ∀ i, MeasurableSet (N i))
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i)) (i : ι) :
    Measurable (onSet N S Z i) := by
  by_cases hi : i ∈ S
  · rw [onSet_of_mem hi]
    exact (HZ i hi).meas
  · rw [onSet_of_not_mem hi]
    exact measurable_one.indicator (hN i)

variable [∀ i, IsProbabilityMeasure (ν i)]

theorem onSet_int (hN : ∀ i, MeasurableSet (N i))
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i)) (i : ι) :
    Integrable (onSet N S Z i) (ν i) := by
  by_cases hi : i ∈ S
  · rw [onSet_of_mem hi]
    exact (HZ i hi).int
  · rw [onSet_of_not_mem hi]
    exact (integrable_const (1 : ℝ)).indicator (hN i)

theorem onSet_size (hN : ∀ i, MeasurableSet (N i))
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i)) (i : ι) :
    ∫ y, |onSet N S Z i y| ∂ν i ≤ 1 := by
  by_cases hi : i ∈ S
  · rw [onSet_of_mem hi]
    exact (HZ i hi).size
  · rw [onSet_of_not_mem hi]
    have h1 : ∀ y, |(N i).indicator (1 : X i → ℝ) y| = (N i).indicator (1 : X i → ℝ) y := fun y ↦
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    calc ∫ y, |(N i).indicator (1 : X i → ℝ) y| ∂ν i = ∫ y, (N i).indicator (1 : X i → ℝ) y ∂ν i :=
          integral_congr_ae (Filter.Eventually.of_forall h1)
      _ = (ν i).real (N i) := integral_indicator_one (hN i)
      _ ≤ 1 := measureReal_le_one

variable [Fintype ι] [Fintype T] {ε c₀ η : ℝ} {K : ℕ}

/-- The product of the functions on the near sets: what the theorems below ask of it. -/
theorem onSet_product (HL : NearLegs ν N e ε)
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i)) :
    Measurable (fun x : ∀ i, X i ↦ ∏ i, onSet N S Z i (x i)) ∧
      Integrable (fun x : ∀ i, X i ↦ ∏ i, onSet N S Z i (x i)) (Measure.pi ν) ∧
      (∀ x : ∀ i, X i, ∏ i, onSet N S Z i (x i) ≠ 0 → ∀ i, x i ∈ N i) ∧
      ∫ x, |∏ i, onSet N S Z i (x i)| ∂Measure.pi ν ≤ 1 := by
  refine ⟨Finset.measurable_fun_prod _ fun i _ ↦
      (onSet_meas HL.near_meas HZ i).comp (measurable_pi_apply i),
    Integrable.fintype_prod_dep fun i ↦ onSet_int HL.near_meas HZ i, fun x hx i ↦ ?_, ?_⟩
  · by_contra h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (onSet_off HZ h))
  · have e1 : ∫ x, |∏ i, onSet N S Z i (x i)| ∂Measure.pi ν =
        ∫ x, ∏ i, |onSet N S Z i (x i)| ∂Measure.pi ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Finset.abs_prod _ _)
    have e2 : ∫ x, ∏ i, |onSet N S Z i (x i)| ∂Measure.pi ν = ∏ i, ∫ y, |onSet N S Z i y| ∂ν i :=
      integral_fintype_prod_eq_prod fun i y ↦ |onSet N S Z i y|
    rw [e1, e2]
    exact Finset.prod_le_one₀ (fun i _ ↦ integral_nonneg fun y ↦ abs_nonneg _) fun i _ ↦
      onSet_size HL.near_meas HZ i

/-- **(4) `orderTerm`.** THE TERM OF THE ORDER `K` of the mean of the product of the functions of
    the clusters of `S`: its integral against the `K`-th power of the coupling over `K!`, under
    the product of the laws. -/
def orderTerm (ν : ∀ i, Measure (X i)) (N : ∀ i, Set (X i)) (e : T → ∀ i, X i → ℝ)
    (S : Finset ι) (Z : ∀ i, X i → ℝ) (K : ℕ) : ℝ :=
  (∫ x, (∏ i, onSet N S Z i (x i)) * coupling e x ^ K ∂Measure.pi ν) / K.factorial

/-- **(4) `abs_orderTerm_le`.** The term of the order `K` is at most `ε ^ K`. -/
theorem abs_orderTerm_le (HL : NearLegs ν N e ε)
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i)) (hε : 0 ≤ ε) :
    |orderTerm ν N e S Z K| ≤ ε ^ K := by
  obtain ⟨-, hint, hsupp, hone⟩ := onSet_product HL HZ
  have h1 : |∫ x, (∏ i, onSet N S Z i (x i)) * coupling e x ^ K ∂Measure.pi ν| ≤ ε ^ K := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, (∏ i, onSet N S Z i (x i)) * coupling e x ^ K ∂Measure.pi ν‖ ≤
          ∫ x, ε ^ K * |∏ i, onSet N S Z i (x i)| ∂Measure.pi ν := by
          refine norm_integral_le_of_norm_le (hint.abs.const_mul (ε ^ K))
            (Filter.Eventually.of_forall fun x ↦ ?_)
          change ‖(∏ i, onSet N S Z i (x i)) * coupling e x ^ K‖ ≤
            ε ^ K * |∏ i, onSet N S Z i (x i)|
          rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
          by_cases h : ∏ i, onSet N S Z i (x i) = 0
          · rw [h, abs_zero, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (HL.small x (hsupp x h)) K) (abs_nonneg _)
      _ = ε ^ K * ∫ x, |∏ i, onSet N S Z i (x i)| ∂Measure.pi ν := integral_const_mul _ _
      _ ≤ ε ^ K * 1 := mul_le_mul_of_nonneg_left hone (pow_nonneg hε K)
      _ = ε ^ K := mul_one _
  have h2 : (1 : ℝ) ≤ K.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos K)
  unfold orderTerm
  rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one h2)]
  exact (div_le_self (abs_nonneg _) h2).trans h1

/-- **(4) `abs_integral_exp_sub_orderTerm_le`.** THE FIRST ORDER THAT IS SEEN: where every word of
    fewer than `K` terms leaves a cluster of `S` with too few ends, the mean of the product under
    the exponential of the coupling is its term of the order `K` within `2 ε ^ (K + 1)`. -/
theorem abs_integral_exp_sub_orderTerm_le (HL : NearLegs ν N e ε)
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i))
    (hlow : LowOrder d t S K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |∫ x, (∏ i, onSet N S Z i (x i)) * Real.exp (coupling e x) ∂Measure.pi ν -
        orderTerm ν N e S Z K| ≤ 2 * ε ^ (K + 1) := by
  obtain ⟨B, hB⟩ := HL.leg_bdd
  obtain ⟨-, hint, hsupp, hone⟩ := onSet_product HL HZ
  have HT := abs_integral_mul_exp_sub_le hint (measurable_coupling HL.leg_meas) hε1
    (fun x hx ↦ HL.small x (hsupp x hx)) (K := K + 1) (Nat.succ_pos K)
  have z : ∀ k ∈ Finset.range K,
      (∫ x, (∏ i, onSet N S Z i (x i)) * coupling e x ^ k ∂Measure.pi ν) / k.factorial = 0 :=
    fun k hk ↦ by
      have h1 := integral_prod_mul_coupling_pow HL.leg_meas
        (fun i ↦ onSet_int HL.near_meas HZ i) (B := B) (fun τ i y hy ↦ hB τ i y (by
          by_contra h
          exact hy (onSet_off HZ h))) k
      have h2 : ∑ s : Fin k → T, ∏ i, ∫ y, onSet N S Z i y * ∏ j, e (s j) i y ∂ν i = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        obtain ⟨i, hi, h⟩ := hlow k (Finset.mem_range.mp hk) s
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [onSet_of_mem hi]
        exact (HZ i hi).unseen k s h
      rw [h1, h2, zero_div]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero z, zero_add] at HT
  refine HT.trans ?_
  calc 2 * ε ^ (K + 1) * ∫ x, |∏ i, onSet N S Z i (x i)| ∂Measure.pi ν ≤ 2 * ε ^ (K + 1) * 1 :=
        mul_le_mul_of_nonneg_left hone (mul_nonneg zero_le_two (pow_nonneg hε _))
    _ = 2 * ε ^ (K + 1) := mul_one _

/-- **(4) `abs_integral_tilt_sub_orderTerm_le`.** THE MEAN OF A PRODUCT OF FUNCTIONS OF CLUSTERS
    under a density that is nearly the exponential of the coupling is `c₀` times its first order
    that is seen, within `2 |c₀| ε ^ (K + 1) + 3 η`. -/
theorem abs_integral_tilt_sub_orderTerm_le (HL : NearLegs ν N e ε) {w : (∀ i, X i) → ℝ}
    (Hw : NearTilt N e c₀ η w)
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) (t i) (Z i))
    (hlow : LowOrder d t S K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) :
    |∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν - c₀ * orderTerm ν N e S Z K| ≤
      2 * |c₀| * ε ^ (K + 1) + 3 * η := by
  obtain ⟨hmeas, hint, hsupp, hone⟩ := onSet_product HL HZ
  have h1 := abs_integral_exp_sub_orderTerm_le HL HZ hlow hε hε1
  have hF : Measurable fun x : ∀ i, X i ↦ (∏ i ∈ S, Z i (x i)) * w x :=
    (Finset.measurable_fun_prod S fun i hi ↦
      (HZ i hi).meas.comp (measurable_pi_apply i)).mul Hw.meas
  have near : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) →
      ∏ i, onSet N S Z i (x i) = ∏ i ∈ S, Z i (x i) := fun x hx ↦ by
    have h : ∀ i, onSet N S Z i (x i) = if i ∈ S then Z i (x i) else 1 := fun i ↦ by
      by_cases hi : i ∈ S
      · rw [onSet_of_mem hi, ite_eq_left hi]
      · rw [onSet_of_not_mem hi, ite_eq_right hi]
        exact Set.indicator_of_mem (hx i) _
    rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_ite_mem_eq]
  have h2 := abs_integral_sub_tilt_le (c₀ := c₀)
    (F := fun x : ∀ i, X i ↦ (∏ i ∈ S, Z i (x i)) * w x) hmeas hint
    (measurable_coupling HL.leg_meas) hF hη hε1 (fun x hx ↦ HL.small x (hsupp x hx)) fun x ↦ by
      by_cases hx : ∀ i, x i ∈ N i
      · rw [near x hx]
        have e2 : (∏ i ∈ S, Z i (x i)) * w x -
            c₀ * ((∏ i ∈ S, Z i (x i)) * Real.exp (coupling e x)) =
              (∏ i ∈ S, Z i (x i)) * (w x - c₀ * Real.exp (coupling e x)) := by ring
        rw [e2, abs_mul]
        calc |∏ i ∈ S, Z i (x i)| * |w x - c₀ * Real.exp (coupling e x)| ≤
              |∏ i ∈ S, Z i (x i)| * (η * Real.exp (coupling e x)) :=
              mul_le_mul_of_nonneg_left (Hw.near x hx) (abs_nonneg _)
          _ = η * (|∏ i ∈ S, Z i (x i)| * Real.exp (coupling e x)) := by ring
      · push Not at hx
        have hz : ∏ i, onSet N S Z i (x i) = 0 := by
          by_contra h
          obtain ⟨i, hi⟩ := hx
          exact hi (hsupp x h i)
        rw [hz, Hw.off x hx, mul_zero, zero_mul, mul_zero, sub_zero, abs_zero, zero_mul, mul_zero]
  have h3 : |c₀ * ∫ x, (∏ i, onSet N S Z i (x i)) * Real.exp (coupling e x) ∂Measure.pi ν -
      c₀ * orderTerm ν N e S Z K| ≤ |c₀| * (2 * ε ^ (K + 1)) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h4 : 3 * η * ∫ x, |∏ i, onSet N S Z i (x i)| ∂Measure.pi ν ≤ 3 * η :=
    mul_le_of_le_one_right (mul_nonneg (by norm_num) hη) hone
  refine (abs_sub_le _ _ _).trans ((add_le_add (h2.trans h4) h3).trans (le_of_eq ?_))
  ring

/-- The term of the order zero without functions is the number one. -/
theorem orderTerm_empty (HL : NearLegs ν N e ε) : orderTerm ν N e ∅ Z 0 = 1 := by
  have h1 : ∫ x, ∏ i, onSet N ∅ Z i (x i) ∂Measure.pi ν = 1 := by
    have e1 : ∫ x, ∏ i, onSet N ∅ Z i (x i) ∂Measure.pi ν = ∏ i, ∫ y, onSet N ∅ Z i y ∂ν i :=
      integral_fintype_prod_eq_prod fun i y ↦ onSet N ∅ Z i y
    rw [e1]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [onSet_of_not_mem (Finset.notMem_empty i)]
    exact (integral_indicator_one (HL.near_meas i)).trans (HL.full i)
  unfold orderTerm
  simp only [pow_zero, mul_one, h1, Nat.factorial_zero, Nat.cast_one, div_one]

omit [DecidableEq ι] in
/-- **(4) `abs_number_sub_one_le`.** THE NUMBER OF THE DENSITY: where the total mass of the
    density is within `σ` of one, the number `c₀` is at most two and within `4 ε + (3 η + σ)` of
    one. -/
theorem abs_number_sub_one_le (HL : NearLegs ν N e ε) {w : (∀ i, X i) → ℝ}
    (Hw : NearTilt N e c₀ η w) {σ : ℝ} (hσ : |∫ x, w x ∂Measure.pi ν - 1| ≤ σ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 8) (hη : 0 ≤ η) (hr : 3 * η + σ ≤ 1 / 2) :
    |c₀| ≤ 2 ∧ |c₀ - 1| ≤ 4 * ε + (3 * η + σ) := by
  classical
  have h1 := abs_integral_tilt_sub_orderTerm_le (d := fun _ _ ↦ 0) (t := fun _ ↦ 0) (S := ∅)
    (Z := fun _ _ ↦ 0) (K := 0) HL Hw (fun i hi ↦ absurd hi (Finset.notMem_empty i))
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hε (hε1.trans (by norm_num)) hη
  rw [orderTerm_empty HL, mul_one, zero_add, pow_one] at h1
  simp only [Finset.prod_empty, one_mul] at h1
  have h2 : |c₀ - 1| ≤ 2 * |c₀| * ε + 3 * η + σ := by
    calc |c₀ - 1| ≤ |c₀ - ∫ x, w x ∂Measure.pi ν| + |∫ x, w x ∂Measure.pi ν - 1| :=
          abs_sub_le _ _ _
      _ ≤ 2 * |c₀| * ε + 3 * η + σ := add_le_add ((abs_sub_comm _ _).trans_le h1) hσ
  have h3 : |c₀| ≤ |c₀ - 1| + 1 := by
    have h := abs_sub_abs_le_abs_sub c₀ 1
    rw [abs_one] at h
    linarith
  have h4 : 2 * |c₀| * ε ≤ 2 * |c₀| * (1 / 8) :=
    mul_le_mul_of_nonneg_left hε1 (mul_nonneg zero_le_two (abs_nonneg _))
  have h5 : |c₀| ≤ 2 := by linarith
  have h6 : 2 * |c₀| * ε ≤ 2 * 2 * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 zero_le_two) hε
  exact ⟨h5, by linarith⟩

end Near

/-! ## Section 5. The covariance and the fourth cumulant of functions of four clusters -/

section Cumulants

/-- **(5) `rawCumFour`.** The fourth cumulant of four functions from the means `m S` of the
    products of the functions of the sets `S`. -/
def rawCumFour (m : Finset (Fin 4) → ℝ) : ℝ :=
  m {0, 1, 2, 3} - m {0, 1, 2} * m {3} - m {0, 1, 3} * m {2} - m {0, 2, 3} * m {1} -
    m {1, 2, 3} * m {0} - m {0, 1} * m {2, 3} - m {0, 2} * m {1, 3} - m {0, 3} * m {1, 2} +
    2 * (m {0, 1} * m {2} * m {3} + m {0, 2} * m {1} * m {3} + m {0, 3} * m {1} * m {2} +
      m {1, 2} * m {0} * m {3} + m {1, 3} * m {0} * m {2} + m {2, 3} * m {0} * m {1}) -
    6 * (m {0} * m {1} * m {2} * m {3})

/-- **(5) `potCumFour_eq_rawCumFour`.** The fourth cumulant under the weight `exp (-Φ)` is the one
    of the means of the products. -/
theorem potCumFour_eq_rawCumFour {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → ℝ)
    (Z : Fin 4 → Ω → ℝ) :
    potCumFour μ Φ (Z 0) (Z 1) (Z 2) (Z 3) =
      rawCumFour fun S ↦ potMean μ Φ fun ξ ↦ ∏ i ∈ S, Z i ξ := by
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin 4) → ℝ,
      M = fun S ↦ potMean μ Φ fun ξ ↦ ∏ i ∈ S, Z i ξ := ⟨_, rfl⟩
  have m1 : ∀ a : Fin 4, M {a} = potMean μ Φ (Z a) := fun a ↦ by
    rw [hM]
    exact congrArg (potMean μ Φ) (funext fun ξ ↦ Finset.prod_singleton _ _)
  have m2 : ∀ a b : Fin 4, a ≠ b → M {a, b} = potMean μ Φ fun ξ ↦ Z a ξ * Z b ξ :=
    fun a b hab ↦ by
      rw [hM]
      exact congrArg (potMean μ Φ) (funext fun ξ ↦ Finset.prod_pair hab)
  have m3 : ∀ a b c : Fin 4, a ∉ ({b, c} : Finset (Fin 4)) → b ≠ c →
      M {a, b, c} = potMean μ Φ fun ξ ↦ Z a ξ * Z b ξ * Z c ξ := fun a b c ha hbc ↦ by
    rw [hM]
    refine congrArg (potMean μ Φ) (funext fun ξ ↦ ?_)
    rw [Finset.prod_insert ha, Finset.prod_pair hbc, mul_assoc]
  have m4 : M {0, 1, 2, 3} = potMean μ Φ fun ξ ↦ Z 0 ξ * Z 1 ξ * Z 2 ξ * Z 3 ξ := by
    rw [hM]
    refine congrArg (potMean μ Φ) (funext fun ξ ↦ ?_)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), ← mul_assoc, ← mul_assoc]
  rw [← hM]
  unfold potCumFour rawCumFour
  rw [m4, m3 0 1 2 (by decide) (by decide), m3 0 1 3 (by decide) (by decide),
    m3 0 2 3 (by decide) (by decide), m3 1 2 3 (by decide) (by decide), m2 0 1 (by decide),
    m2 0 2 (by decide), m2 0 3 (by decide), m2 1 2 (by decide), m2 1 3 (by decide),
    m2 2 3 (by decide), m1, m1, m1, m1]

theorem abs_mul_le_of_abs_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

variable {ε ρ : ℝ}

/-- The products of the sizes of the means. -/
theorem sizes_of_means (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (6 * ε ^ 3 + ρ) * (6 * ε ^ 2 + ρ) ≤ 36 * ε ^ 5 + 13 * ρ ∧
      (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) ≤ 36 * ε ^ 4 + 13 * ρ ∧
      (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) ≤ 216 * ε ^ 5 + 127 * ρ ∧
      (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) ≤
        1296 * ε ^ 5 + 1105 * ρ := by
  have r : ∀ k : ℕ, ε ^ k * ρ ≤ ρ := fun k ↦ mul_le_of_le_one_left hρ (pow_le_one₀ hε hε1)
  have rr : ρ * ρ ≤ ρ := mul_le_of_le_one_left hρ hρ1
  have p6 : ε ^ 6 ≤ ε ^ 5 := pow_le_pow_of_le_one hε hε1 (by norm_num)
  have p8 : ε ^ 8 ≤ ε ^ 5 := pow_le_pow_of_le_one hε hε1 (by norm_num)
  have hA : 0 ≤ 6 * ε ^ 2 + ρ := by positivity
  have q2 : (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) ≤ 36 * ε ^ 4 + 13 * ρ := by
    calc (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) = 36 * ε ^ 4 + 12 * (ε ^ 2 * ρ) + ρ * ρ := by ring
      _ ≤ 36 * ε ^ 4 + 13 * ρ := by linarith [r 2]
  refine ⟨?_, q2, ?_, ?_⟩
  · calc (6 * ε ^ 3 + ρ) * (6 * ε ^ 2 + ρ) =
          36 * ε ^ 5 + 6 * (ε ^ 3 * ρ) + 6 * (ε ^ 2 * ρ) + ρ * ρ := by ring
      _ ≤ 36 * ε ^ 5 + 13 * ρ := by linarith [r 2, r 3]
  · calc (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) ≤
          (36 * ε ^ 4 + 13 * ρ) * (6 * ε ^ 2 + ρ) := mul_le_mul_of_nonneg_right q2 hA
      _ = 216 * ε ^ 6 + 36 * (ε ^ 4 * ρ) + 78 * (ε ^ 2 * ρ) + 13 * (ρ * ρ) := by ring
      _ ≤ 216 * ε ^ 5 + 127 * ρ := by linarith [r 2, r 4]
  · calc (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) =
          (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) * ((6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ)) := by ring
      _ ≤ (36 * ε ^ 4 + 13 * ρ) * (36 * ε ^ 4 + 13 * ρ) :=
          mul_le_mul q2 q2 (mul_nonneg hA hA) (by positivity)
      _ = 1296 * ε ^ 8 + 936 * (ε ^ 4 * ρ) + 169 * (ρ * ρ) := by ring
      _ ≤ 1296 * ε ^ 5 + 1105 * ρ := by linarith [r 4]

/-- Two pairs: the product of two means that are near `c o` and `c o'`, for a number `c` near one,
    is near `o o'`. -/
theorem abs_pair_product_sub_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {c x y o o' : ℝ} (hc : |c| ≤ 2) (hc1 : |c - 1| ≤ 4 * ε + ρ) (hy : |y| ≤ 6 * ε ^ 2 + ρ)
    (hx : |x - c * o| ≤ 4 * ε ^ 3 + ρ) (hy' : |y - c * o'| ≤ 4 * ε ^ 3 + ρ) (ho : |o| ≤ ε ^ 2)
    (ho' : |o'| ≤ ε ^ 2) : |x * y - o * o'| ≤ 44 * ε ^ 5 + 16 * ρ := by
  have r : ∀ k : ℕ, ε ^ k * ρ ≤ ρ := fun k ↦ mul_le_of_le_one_left hρ (pow_le_one₀ hε hε1)
  have rr : ρ * ρ ≤ ρ := mul_le_of_le_one_left hρ hρ1
  have k1 := abs_mul_le_of_abs_le hx hy
  have k2 := abs_mul_le_of_abs_le (abs_mul_le_of_abs_le hc ho) hy'
  have hc2 : |c + 1| ≤ 3 := (abs_add_le c 1).trans (by rw [abs_one]; linarith)
  have k3 := abs_mul_le_of_abs_le (abs_mul_le_of_abs_le hc1 hc2) (abs_mul_le_of_abs_le ho ho')
  have e : x * y - o * o' =
      (x - c * o) * y + c * o * (y - c * o') + (c - 1) * (c + 1) * (o * o') := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add k1 k2) k3).trans ?_)
  have e2 : (4 * ε ^ 3 + ρ) * (6 * ε ^ 2 + ρ) + 2 * ε ^ 2 * (4 * ε ^ 3 + ρ) +
      (4 * ε + ρ) * 3 * (ε ^ 2 * ε ^ 2) =
        44 * ε ^ 5 + 4 * (ε ^ 3 * ρ) + 8 * (ε ^ 2 * ρ) + 3 * (ε ^ 4 * ρ) + ρ * ρ := by ring
  rw [e2]
  linarith [r 2, r 3, r 4]

/-- **(5) `abs_rawCumFour_sub_le`.** THE FOURTH CUMULANT FROM THE FIRST ORDERS OF THE MEANS: with
    means of one function of the order `ε²`, of three of the order `ε³`, of two near `c o₂` within
    the order `ε³` and of four near `c o₄` within the order `ε⁵`, `c` near one, the cumulant is
    `o₄` less the three products of pairs within the order `ε⁵`. -/
theorem abs_rawCumFour_sub_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {m o₂ : Finset (Fin 4) → ℝ} {c o₄ : ℝ} (hc : |c| ≤ 2) (hc1 : |c - 1| ≤ 4 * ε + ρ)
    (h1 : ∀ a, |m {a}| ≤ 6 * ε ^ 2 + ρ) (h2 : ∀ a b, a ≠ b → |m {a, b}| ≤ 6 * ε ^ 2 + ρ)
    (h2' : ∀ a b, a ≠ b → |m {a, b} - c * o₂ {a, b}| ≤ 4 * ε ^ 3 + ρ)
    (ho : ∀ a b, a ≠ b → |o₂ {a, b}| ≤ ε ^ 2)
    (h3 : ∀ a b k, a ≠ b → a ≠ k → b ≠ k → |m {a, b, k}| ≤ 6 * ε ^ 3 + ρ)
    (h4 : |m {0, 1, 2, 3} - c * o₄| ≤ 4 * ε ^ 5 + ρ) (ho₄ : |o₄| ≤ ε ^ 4) :
    |rawCumFour m - (o₄ - o₂ {0, 1} * o₂ {2, 3} - o₂ {0, 2} * o₂ {1, 3} -
        o₂ {0, 3} * o₂ {1, 2})| ≤ 11000 * (ε ^ 5 + ρ) := by
  obtain ⟨q1, -, q3, q4⟩ := sizes_of_means hε hε1 hρ hρ1
  have r4 : ε ^ 4 * ρ ≤ ρ := mul_le_of_le_one_left hρ (pow_le_one₀ hε hε1)
  have e5 : 0 ≤ ε ^ 5 := pow_nonneg hε 5
  have t : ∀ {a b k l : Fin 4}, a ≠ b → a ≠ k → b ≠ k →
      |m {a, b, k} * m {l}| ≤ 36 * ε ^ 5 + 13 * ρ := fun {a b k l} u v w ↦
    (abs_mul_le_of_abs_le (h3 a b k u v w) (h1 l)).trans q1
  have s : ∀ {a b k l : Fin 4}, a ≠ b → |m {a, b} * m {k} * m {l}| ≤ 216 * ε ^ 5 + 127 * ρ :=
    fun {a b k l} u ↦
      (abs_mul_le_of_abs_le (abs_mul_le_of_abs_le (h2 a b u) (h1 k)) (h1 l)).trans q3
  have p : ∀ {a b k l : Fin 4}, a ≠ b → k ≠ l →
      |m {a, b} * m {k, l} - o₂ {a, b} * o₂ {k, l}| ≤ 44 * ε ^ 5 + 16 * ρ := fun {a b k l} u v ↦
    abs_pair_product_sub_le hε hε1 hρ hρ1 hc hc1 (h2 k l v) (h2' a b u) (h2' k l v) (ho a b u)
      (ho k l v)
  have f : |m {0} * m {1} * m {2} * m {3}| ≤ 1296 * ε ^ 5 + 1105 * ρ :=
    (abs_mul_le_of_abs_le (abs_mul_le_of_abs_le (abs_mul_le_of_abs_le (h1 0) (h1 1)) (h1 2))
      (h1 3)).trans q4
  have g : |m {0, 1, 2, 3} - o₄| ≤ 8 * ε ^ 5 + 2 * ρ := by
    have g1 := abs_mul_le_of_abs_le hc1 ho₄
    have g2 : m {0, 1, 2, 3} - o₄ = (m {0, 1, 2, 3} - c * o₄) + (c - 1) * o₄ := by ring
    rw [g2]
    refine (abs_add_le _ _).trans ((add_le_add h4 g1).trans ?_)
    have g3 : 4 * ε ^ 5 + ρ + (4 * ε + ρ) * ε ^ 4 = 8 * ε ^ 5 + ρ + ε ^ 4 * ρ := by ring
    rw [g3]
    linarith
  have t1 := abs_le.mp (t (a := 0) (b := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide))
  have t2 := abs_le.mp (t (a := 0) (b := 1) (k := 3) (l := 2) (by decide) (by decide) (by decide))
  have t3 := abs_le.mp (t (a := 0) (b := 2) (k := 3) (l := 1) (by decide) (by decide) (by decide))
  have t4 := abs_le.mp (t (a := 1) (b := 2) (k := 3) (l := 0) (by decide) (by decide) (by decide))
  have s1 := abs_le.mp (s (a := 0) (b := 1) (k := 2) (l := 3) (by decide))
  have s2 := abs_le.mp (s (a := 0) (b := 2) (k := 1) (l := 3) (by decide))
  have s3 := abs_le.mp (s (a := 0) (b := 3) (k := 1) (l := 2) (by decide))
  have s4 := abs_le.mp (s (a := 1) (b := 2) (k := 0) (l := 3) (by decide))
  have s5 := abs_le.mp (s (a := 1) (b := 3) (k := 0) (l := 2) (by decide))
  have s6 := abs_le.mp (s (a := 2) (b := 3) (k := 0) (l := 1) (by decide))
  have p1 := abs_le.mp (p (a := 0) (b := 1) (k := 2) (l := 3) (by decide) (by decide))
  have p2 := abs_le.mp (p (a := 0) (b := 2) (k := 1) (l := 3) (by decide) (by decide))
  have p3 := abs_le.mp (p (a := 0) (b := 3) (k := 1) (l := 2) (by decide) (by decide))
  have f1 := abs_le.mp f
  have g1 := abs_le.mp g
  unfold rawCumFour
  rw [abs_le]
  constructor
  · linarith [t1.2, t2.2, t3.2, t4.2, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, p1.2, p2.2, p3.2, f1.2,
      g1.1]
  · linarith [t1.1, t2.1, t3.1, t4.1, s1.2, s2.2, s3.2, s4.2, s5.2, s6.2, p1.1, p2.1, p3.1, f1.1,
      g1.2]

variable {T : Type*} [Fintype T] {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)]

/-- **(5) `ClusterLaw`.** THE LAW OF THE FIELDS OF FOUR CLUSTERS THAT ARE WEAKLY COUPLED: relative
    to the product of the laws `ν i` of the clusters it has on the near sets the density `w`, the
    exponential of a coupling at most `ε ≤ 1 / 8` whose terms have at most one leg at every
    cluster and two in all; the relative error `η` and the mass `σ` that the density misses have
    `3 η + σ ≤ 1 / 2`. -/
structure ClusterLaw (ν : ∀ i, Measure (X i)) (N : ∀ i, Set (X i)) (e : T → ∀ i, X i → ℝ)
    (d : T → Fin 4 → ℕ) (w : (∀ i, X i) → ℝ) (c₀ ε η σ : ℝ) : Prop where
  /-- the near sets and the legs -/
  legs : NearLegs ν N e ε
  /-- the density -/
  tilt : NearTilt N e c₀ η w
  /-- one end of a term at a cluster -/
  one_end : ∀ τ i, d τ i ≤ 1
  /-- two ends of a term in all -/
  two_ends : ∀ τ, ∑ i, d τ i ≤ 2
  /-- the mass of the density -/
  mass : |∫ x, w x ∂Measure.pi ν - 1| ≤ σ
  /-- the size of the coupling is not negative -/
  eps_nonneg : 0 ≤ ε
  /-- the coupling is small -/
  eps_le : ε ≤ 1 / 8
  /-- the relative error is not negative -/
  eta_nonneg : 0 ≤ η
  /-- the errors are small -/
  rest_le : 3 * η + σ ≤ 1 / 2

variable {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)] {N : ∀ i, Set (X i)}
  {e : T → ∀ i, X i → ℝ} {d : T → Fin 4 → ℕ} {w : (∀ i, X i) → ℝ} {c₀ η σ : ℝ}
  {Z : ∀ i, X i → ℝ}

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- The words of fewer terms than the number of the clusters of `S`. -/
theorem ClusterLaw.lowOrder (H : ClusterLaw ν N e d w c₀ ε η σ) {S : Finset (Fin 4)} {K : ℕ}
    (hS : S.card = K) : LowOrder d (fun _ ↦ 2) S K :=
  lowOrder_of_ends H.two_ends fun k hk ↦ by
    simp only [Finset.sum_const, hS, smul_eq_mul]
    omega

/-- **(5) `ClusterLaw.abs_mean_sub_le`.** The mean of the product of the functions of the clusters
    of `S`, known within `σ` by its part on the near sets, against its first order seen. -/
theorem ClusterLaw.abs_mean_sub_le (H : ClusterLaw ν N e d w c₀ ε η σ) {S : Finset (Fin 4)}
    (HZ : ∀ i ∈ S, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) 2 (Z i)) {K : ℕ}
    (hlow : LowOrder d (fun _ ↦ 2) S K) {r : ℝ}
    (hr : |r - ∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν| ≤ σ) :
    |r - c₀ * orderTerm ν N e S Z K| ≤ 4 * ε ^ (K + 1) + (3 * η + σ) ∧
      |r| ≤ 6 * ε ^ K + (3 * η + σ) := by
  have hε1 : ε ≤ 1 := H.eps_le.trans (by norm_num)
  have h1 := abs_integral_tilt_sub_orderTerm_le H.legs H.tilt HZ hlow H.eps_nonneg hε1
    H.eta_nonneg
  have h2 := (abs_number_sub_one_le H.legs H.tilt H.mass H.eps_nonneg H.eps_le H.eta_nonneg
    H.rest_le).1
  have h3 : 2 * |c₀| * ε ^ (K + 1) ≤ 2 * 2 * ε ^ (K + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two)
      (pow_nonneg H.eps_nonneg _)
  have h4 : |r - c₀ * orderTerm ν N e S Z K| ≤ 4 * ε ^ (K + 1) + (3 * η + σ) :=
    (abs_sub_le _ _ _).trans ((add_le_add hr h1).trans (by linarith))
  have h5 := abs_mul_le_of_abs_le h2 (abs_orderTerm_le (K := K) H.legs HZ H.eps_nonneg)
  have h6 : ε ^ (K + 1) ≤ ε ^ K := pow_le_pow_of_le_one H.eps_nonneg hε1 (Nat.le_succ K)
  refine ⟨h4, ?_⟩
  have h7 : |r| ≤ |r - c₀ * orderTerm ν N e S Z K| + |c₀ * orderTerm ν N e S Z K| := by
    have h := abs_sub_abs_le_abs_sub r (c₀ * orderTerm ν N e S Z K)
    linarith
  linarith

/-- **(5) `ClusterLaw.abs_cov_sub_le`.** THE COVARIANCE OF TWO FUNCTIONS OF CLUSTERS that see
    neither the number one nor single legs is the term of the second order: the integral of their
    product against half the square of the coupling, within `50 (ε³ + 3 η + σ)`. -/
theorem ClusterLaw.abs_cov_sub_le (H : ClusterLaw ν N e d w c₀ ε η σ)
    (HZ : ∀ i, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) 2 (Z i))
    {m : Finset (Fin 4) → ℝ} (hm : ∀ S : Finset (Fin 4), S.Nonempty →
      |m S - ∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν| ≤ σ) {a b : Fin 4} (hab : a ≠ b) :
    |m {a, b} - m {a} * m {b} - orderTerm ν N e {a, b} Z 2| ≤ 50 * (ε ^ 3 + (3 * η + σ)) := by
  have hε1 : ε ≤ 1 := H.eps_le.trans (by norm_num)
  have hσ : 0 ≤ σ := (abs_nonneg _).trans H.mass
  have hρ : 0 ≤ 3 * η + σ := add_nonneg (mul_nonneg (by norm_num) H.eta_nonneg) hσ
  have hρ1 : 3 * η + σ ≤ 1 := H.rest_le.trans (by norm_num)
  have single : ∀ i, |m {i}| ≤ 6 * ε ^ 2 + (3 * η + σ) := fun i ↦
    (H.abs_mean_sub_le (S := {i}) (K := 2) (fun j _ ↦ HZ j) (lowOrder_of_one H.one_end
      (Finset.mem_singleton_self i) le_rfl) (hm {i} (Finset.singleton_nonempty i))).2
  have h2 := (H.abs_mean_sub_le (S := {a, b}) (K := 2) (fun j _ ↦ HZ j)
    (H.lowOrder (Finset.card_pair hab)) (hm {a, b} (Finset.insert_nonempty a {b}))).1
  have h3 := abs_mul_le_of_abs_le (abs_number_sub_one_le H.legs H.tilt H.mass H.eps_nonneg
    H.eps_le H.eta_nonneg H.rest_le).2 (abs_orderTerm_le (S := {a, b}) (Z := Z) (K := 2) H.legs
      (fun j _ ↦ HZ j) H.eps_nonneg)
  have h4 := (abs_mul_le_of_abs_le (single a) (single b)).trans
    (sizes_of_means H.eps_nonneg hε1 hρ hρ1).2.1
  have e : m {a, b} - m {a} * m {b} - orderTerm ν N e {a, b} Z 2 =
      (m {a, b} - c₀ * orderTerm ν N e {a, b} Z 2) + (c₀ - 1) * orderTerm ν N e {a, b} Z 2 +
        -(m {a} * m {b}) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (add_le_add h2 h3) h4).trans ?_
  have p4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one H.eps_nonneg hε1 (by norm_num)
  have r2 : ε ^ 2 * (3 * η + σ) ≤ 3 * η + σ :=
    mul_le_of_le_one_left hρ (pow_le_one₀ H.eps_nonneg hε1)
  have p3 : 0 ≤ ε ^ 3 := pow_nonneg H.eps_nonneg 3
  have e2 : 4 * ε ^ (2 + 1) + (3 * η + σ) + (4 * ε + (3 * η + σ)) * ε ^ 2 +
      (36 * ε ^ 4 + 13 * (3 * η + σ)) =
        8 * ε ^ 3 + ε ^ 2 * (3 * η + σ) + 36 * ε ^ 4 + 14 * (3 * η + σ) := by ring
  rw [e2]
  linarith

/-- **(5) `ClusterLaw.abs_cumFour_sub_le`.** THE FOURTH CUMULANT OF FOUR FUNCTIONS OF CLUSTERS that
    see neither the number one nor single legs is the term of the fourth order less the products of
    the three pairs of terms of the second order, within `11000 (ε⁵ + 3 η + σ)`: ONE ORDER BELOW
    THE SIZE `ε⁴` OF THE TERM ITSELF, for all functions whose moduli have integrals at most one. -/
theorem ClusterLaw.abs_cumFour_sub_le (H : ClusterLaw ν N e d w c₀ ε η σ)
    (HZ : ∀ i, NearFun (ν i) (N i) (fun τ ↦ e τ i) (fun τ ↦ d τ i) 2 (Z i))
    {m : Finset (Fin 4) → ℝ} (hm : ∀ S : Finset (Fin 4), S.Nonempty →
      |m S - ∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν| ≤ σ) :
    |rawCumFour m - (orderTerm ν N e {0, 1, 2, 3} Z 4 -
        orderTerm ν N e {0, 1} Z 2 * orderTerm ν N e {2, 3} Z 2 -
        orderTerm ν N e {0, 2} Z 2 * orderTerm ν N e {1, 3} Z 2 -
        orderTerm ν N e {0, 3} Z 2 * orderTerm ν N e {1, 2} Z 2)| ≤
      11000 * (ε ^ 5 + (3 * η + σ)) := by
  have hε1 : ε ≤ 1 := H.eps_le.trans (by norm_num)
  have hσ : 0 ≤ σ := (abs_nonneg _).trans H.mass
  have hρ : 0 ≤ 3 * η + σ := add_nonneg (mul_nonneg (by norm_num) H.eta_nonneg) hσ
  have hρ1 : 3 * η + σ ≤ 1 := H.rest_le.trans (by norm_num)
  have hnum := abs_number_sub_one_le H.legs H.tilt H.mass H.eps_nonneg H.eps_le H.eta_nonneg
    H.rest_le
  have pair : ∀ a b : Fin 4, a ≠ b →
      |m {a, b} - c₀ * orderTerm ν N e {a, b} Z 2| ≤ 4 * ε ^ (2 + 1) + (3 * η + σ) ∧
        |m {a, b}| ≤ 6 * ε ^ 2 + (3 * η + σ) := fun a b hab ↦
    H.abs_mean_sub_le (S := {a, b}) (K := 2) (fun j _ ↦ HZ j)
      (H.lowOrder (Finset.card_pair hab)) (hm {a, b} (Finset.insert_nonempty a {b}))
  exact abs_rawCumFour_sub_le (o₂ := fun S ↦ orderTerm ν N e S Z 2) H.eps_nonneg hε1 hρ hρ1 hnum.1
    hnum.2
    (fun i ↦ (H.abs_mean_sub_le (S := {i}) (K := 2) (fun j _ ↦ HZ j) (lowOrder_of_one H.one_end
      (Finset.mem_singleton_self i) le_rfl) (hm {i} (Finset.singleton_nonempty i))).2)
    (fun a b hab ↦ (pair a b hab).2) (fun a b hab ↦ (pair a b hab).1)
    (fun a b _ ↦ abs_orderTerm_le H.legs (fun j _ ↦ HZ j) H.eps_nonneg)
    (fun a b k hab hak hbk ↦ (H.abs_mean_sub_le (S := {a, b, k}) (K := 3) (fun j _ ↦ HZ j)
      (H.lowOrder (Finset.card_eq_three.mpr ⟨a, b, k, hab, hak, hbk, rfl⟩))
      (hm {a, b, k} (Finset.insert_nonempty a {b, k}))).2)
    (H.abs_mean_sub_le (S := {0, 1, 2, 3}) (K := 4) (fun j _ ↦ HZ j) (H.lowOrder (by decide))
      (hm {0, 1, 2, 3} (Finset.insert_nonempty 0 {1, 2, 3}))).1
    (abs_orderTerm_le H.legs (fun j _ ↦ HZ j) H.eps_nonneg)

end Cumulants

end

end Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D
