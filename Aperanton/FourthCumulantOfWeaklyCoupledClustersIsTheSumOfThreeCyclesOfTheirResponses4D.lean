/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D
import Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D

/-!
# The fourth cumulant of functions of weakly coupled clusters is the sum of three cycles

Namespace `Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D`.

## What it binds

The expansion in words and the first orders of the means of functions of weakly coupled clusters
(`coupling`, `Unseen`, `NearFun`, `NearLegs`, `NearTilt`, `orderTerm`, `ClusterLaw`, `rawCumFour`,
the module CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D); the three cycles
through four indices (`threeCycles`, root 2795).

## What it holds

1. THE SIX PAIRS (`pairFst`, `pairSnd`, `pairFst_ne_pairSnd`, `pairEnds`, `pairLeg`, `legNum`,
   `legIdx`, `pairEnds_le_one`, `sum_pairEnds`, `pairLeg_of_end`, `pairLeg_of_no_end`,
   `prod_pairLeg`): four clusters whose fields are read through finitely many legs, coupled in
   pairs. `coupling_pairLeg`: the coupling is the sum over the six pairs of bilinear forms
   (`pairForm`, `pairForm_smul`, `pairForm_zero_left`, `pairForm_zero_right`) of the legs.
2. THE FINITE MODEL OF A FUNCTION (`modelVec`, `modelWeight`, `modelLeg`, `sum_modelWeight_seen`,
   `sum_modelWeight_unseen`, `sum_model_seen`): for every current the second difference at the
   signs (`signDiff`, `signDiff_sum`, `signDiff_square`); `signDiff_four`: THE FOUR SECOND
   DIFFERENCES OF THE FOURTH POWER of a form in four signs are `16 (24 (three cycles) + 6 (three
   products of two squares))`.
3. THE RESPONSE (`Response`): a function of one cluster whose integrals against the number one and
   against single legs are zero and whose integral against two legs is
   `2 ∑ j, α j (c j k) (c j l)`, `j` in a finite set of currents. The function and its model have
   the same integrals against every word of at most two legs (`Response.word_zero`,
   `Response.word`, `integral_word`, `sum_word`, `word_eq_model`, `Response.unseen`).
   `Response.abs_mean_sub_response_le`: ONE CLUSTER IN A SMALL FIELD `h` of its legs has the mean
   `c₀ ∑ j, α j (h · c j)²` within `2 |c₀| ε³ + 3 η` times the integral of the modulus.
4. THE LOWEST ORDER IS THAT OF THE MODEL (`sum_prod_mul_coupling_pow`, `ends_of_word`,
   `prod_words_eq`, `orderTerm_eq_model`): a word of as many terms as clusters gives every cluster
   exactly two ends or leaves one with fewer.
5. THE VALUES (`curSum`, `curSum_congr`, `curSum_mul_left`, `curSum_mul_right`, `curSum_add`,
   `signDiff_curSum`, `fourSum`, `fourSum_congr`, `fourSum_lin`, `fourSum_pairs`, `pairCycles`,
   `pairSquares`, `clusterSum`, `clusterSum_seen`, `clusterSum_unseen`, `fourEquiv`,
   `sum_fin_four`, `sum_model_four`, `clusterSum_four`, `clusterSum_two`, `pairSum`, `pairSum_vec`,
   `pairEntry`, `coupling_eq_pairSum`, `sum_model_coupling`, `sum_model_pair`, `sum_model_all`):
   the models of two and of four clusters, evaluated.
6. THE COVARIANCE AND THE FOURTH CUMULANT (`pairNum`, `currentNum`, `clusterSet`,
   `sum_clusterSet`, `nearFun_of_response`, `clusterLaw_of_pairs`, `orderTerm_pair`,
   `orderTerm_four_sub_pairs`, `sum_cycles_eq`): with the number `g i j` of two currents of two
   clusters, the coupling of the clusters at their vectors,
   `ClusterLaw.abs_cov_sub_response_le`: the covariance of two functions is
   `∑ i, α i ∑ j, α j (2 (g i j)²)` within `50 (ε³ + 3 η + σ)`;
   `ClusterLaw.abs_cumFour_sub_cycles_le`: THE FOURTH CUMULANT OF FOUR FUNCTIONS IS
   `∑ i, α i ∑ j, α j ∑ k, α k ∑ l, α l (16 · the three cycles of g through i, j, k, l)` within
   `11000 (ε⁵ + 3 η + σ)`. The products of pairs cancel exactly.

## From which hypotheses

Four clusters, for each any measurable space and any probability law that lives on its near set,
finitely many legs, measurable and bounded there; relative to the product of the four laws a density
that is `c₀ exp` of the six bilinear forms within the relative error `η` on the near sets, and the
mass `σ` elsewhere; the forms at most `ε ≤ 1 / 8`, `3 η + σ ≤ 1 / 2`. The functions are measurable,
zero off the near sets, with integrals of the moduli at most one and with a response. Nothing is
asked of their derivatives, and nothing of the laws of the single clusters.

## The constants at the values the hypotheses force

The numbers `16`, `2` and `24`, `6` are exact. For four places at the distance `D` in units of a
level of sharpness `κ` the numbers `g i j` are of the order `D⁻⁴`; the main term of the fourth
cumulant is of the order `D⁻¹⁶`, its error `11000 ε⁵` of the order `D⁻²⁰` up to powers of `log κ`,
and the error `11000 (3 η + σ)` of the order `κ⁻¹ᐟ²` up to powers of `log κ`: with `D` a power of
`log κ` above those in `ε`, and then `κ` large, both are below the main term.

## The controls

Four standard Gaussian variables `x₀, …, x₃` with small covariances `t a b`, one leg `x a` for every
cluster and the functions `x a ² - 1`: the response is `∫ (x² - 1) x² = 2`, so one current with
`α = 1`, `c = 1`, and `g = t`. The covariance of two squares is `2 t²`; the fourth cumulant of the
four squares is `2³` times the sum over the six cyclic orders of the products of the covariances,
`16` times the sum of the three cycles. For independent clusters `g = 0` and every term is zero.

## The row

Root 2795 holds the same three cycles for functions that are quadratic in currents, under a weight
with a linear equation of motion. Here the functions are any measurable ones and the currents are
those of their responses under the laws of the single clusters.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube fields. The sum in 6 has the form of the sum
of three cycles over four finite sets of currents for which a lower bound holds when the numbers
`g` are near the entries of the lattice projection at four places of the main diagonal
(`exists_cluster_floor`, the module
FourTermOfClustersOfCurrentsRoundFourPointsOfTheMainDiagonalIsPositive4D). By 3 the response is the
one number of a block of a cube field that a step over several levels carries on.

## The names it supplies

`pairFst`; `pairSnd`; `pairFst_ne_pairSnd`; `pairEnds`; `pairLeg`; `legNum`; `legIdx`;
`pairEnds_le_one`; `sum_pairEnds`; `pairLeg_of_end`; `pairLeg_of_no_end`; `prod_pairLeg`;
`pairForm`; `pairForm_smul`; `pairForm_zero_left`; `pairForm_zero_right`; `coupling_pairLeg`;
`modelVec`; `modelWeight`; `modelLeg`; `signDiff`; `sum_modelWeight_seen`;
`sum_modelWeight_unseen`; `sum_model_seen`; `signDiff_sum`; `signDiff_square`; `signDiff_four`;
`Response`; `Response.word_zero`; `Response.word`; `Response.abs_mean_sub_response_le`;
`integral_word`; `sum_word`; `word_eq_model`; `Response.unseen`; `sum_prod_mul_coupling_pow`;
`ends_of_word`; `prod_words_eq`; `orderTerm_eq_model`; `curSum`; `curSum_congr`;
`curSum_mul_left`; `curSum_mul_right`; `curSum_add`; `signDiff_curSum`; `fourSum`;
`fourSum_congr`; `fourSum_lin`; `fourSum_pairs`; `pairCycles`; `pairSquares`; `clusterSum`;
`clusterSum_seen`; `clusterSum_unseen`; `fourEquiv`; `sum_fin_four`; `sum_model_four`;
`clusterSum_four`; `clusterSum_two`; `pairSum`; `pairSum_vec`; `pairEntry`; `coupling_eq_pairSum`;
`sum_model_coupling`; `sum_model_pair`; `sum_model_all`; `pairNum`; `currentNum`; `clusterSet`;
`sum_clusterSet`; `nearFun_of_response`; `clusterLaw_of_pairs`; `orderTerm_pair`;
`orderTerm_four_sub_pairs`; `sum_cycles_eq`; `ClusterLaw.abs_cov_sub_response_le`;
`ClusterLaw.abs_cumFour_sub_cycles_le`.

## The domain of the statement

1 to 5: every finite set of legs and of currents. 6: four clusters; the pairs are the pairs among
them.
-/

set_option autoImplicit false

namespace Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D

open MeasureTheory
open Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D (threeCycles)

noncomputable section

/-! ## Section 1. The six pairs of four clusters and a bilinear coupling of their legs -/

section Pairs

variable {K : Type*} {X : Fin 4 → Type*}

/-- **(1) `pairFst`.** The first cluster of a pair; the six pairs are `01, 02, 03, 12, 13, 23`. -/
def pairFst : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- **(1) `pairSnd`.** The second cluster of a pair. -/
def pairSnd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

theorem pairFst_ne_pairSnd : ∀ p, pairFst p ≠ pairSnd p := by decide

/-- **(1) `pairEnds`.** The ends of the term `(p, k, l)`: one at each of the two clusters of the
    pair. -/
def pairEnds (τ : Fin 6 × K × K) (i : Fin 4) : ℕ :=
  if i = pairFst τ.1 ∨ i = pairSnd τ.1 then 1 else 0

/-- **(1) `pairLeg`.** The legs of the term `(p, k, l)`: the number `b p k l` times the leg `k` at
    the first cluster of the pair, the leg `l` at the second, the number one elsewhere. -/
def pairLeg (f : ∀ i, K → X i → ℝ) (b : Fin 6 → K → K → ℝ) (τ : Fin 6 × K × K) (i : Fin 4)
    (y : X i) : ℝ :=
  if i = pairFst τ.1 then b τ.1 τ.2.1 τ.2.2 * f i τ.2.1 y
  else if i = pairSnd τ.1 then f i τ.2.2 y else 1

/-- The number that a term carries at a cluster. -/
def legNum (b : Fin 6 → K → K → ℝ) (τ : Fin 6 × K × K) (i : Fin 4) : ℝ :=
  if i = pairFst τ.1 then b τ.1 τ.2.1 τ.2.2 else 1

/-- The leg of a term at a cluster. -/
def legIdx (τ : Fin 6 × K × K) (i : Fin 4) : K := if i = pairFst τ.1 then τ.2.1 else τ.2.2

theorem pairEnds_le_one (τ : Fin 6 × K × K) (i : Fin 4) : pairEnds τ i ≤ 1 := by
  unfold pairEnds
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1

theorem sum_pairEnds (τ : Fin 6 × K × K) : ∑ i, pairEnds τ i = 2 := by
  have h : ∀ p : Fin 6, ∑ i : Fin 4, (if i = pairFst p ∨ i = pairSnd p then 1 else 0) = 2 := by
    decide
  exact h τ.1

variable {f : ∀ i, K → X i → ℝ} {b : Fin 6 → K → K → ℝ} {τ : Fin 6 × K × K} {i : Fin 4}

theorem pairLeg_of_end (h : pairEnds τ i ≠ 0) (y : X i) :
    pairLeg f b τ i y = legNum b τ i * f i (legIdx τ i) y := by
  unfold pairLeg legNum legIdx
  by_cases h1 : i = pairFst τ.1
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
  · have h2 : i = pairSnd τ.1 := by
      by_contra h3
      exact h (ite_eq_right fun h4 ↦ h4.elim h1 h3)
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_right h1, one_mul]

theorem pairLeg_of_no_end (h : pairEnds τ i = 0) (y : X i) : pairLeg f b τ i y = 1 := by
  have h1 : ¬(i = pairFst τ.1 ∨ i = pairSnd τ.1) := fun h2 ↦ by
    have h3 : pairEnds τ i = 1 := ite_eq_left h2
    omega
  exact (ite_eq_right fun h2 ↦ h1 (Or.inl h2)).trans (ite_eq_right fun h2 ↦ h1 (Or.inr h2))

/-- **(1) `prod_pairLeg`.** The product of the legs of a word at a cluster is a number times the
    product of the legs of its terms with an end there. -/
theorem prod_pairLeg {n : ℕ} (s : Fin n → Fin 6 × K × K) (y : X i) :
    ∏ j, pairLeg f b (s j) i y =
      (∏ j, legNum b (endWord (fun τ ↦ pairEnds τ i) s j) i) *
        ∏ j, f i (legIdx (endWord (fun τ ↦ pairEnds τ i) s j) i) y := by
  refine (prod_endWord (d := fun τ ↦ pairEnds τ i) s (g := fun τ ↦ pairLeg f b τ i y)
    fun τ hτ ↦ pairLeg_of_no_end hτ y).symm.trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ pairLeg_of_end (endWord_ne (fun τ ↦ pairEnds τ i) s j) y

/-- **(1) `pairForm`.** The bilinear form of the numbers `b` on two vectors of legs. -/
def pairForm [Fintype K] (b : K → K → ℝ) (u v : K → ℝ) : ℝ := ∑ k, ∑ l, b k l * u k * v l

variable [Fintype K]

theorem pairForm_smul (β : K → K → ℝ) (u v : K → ℝ) (s t : ℝ) :
    pairForm β (s • u) (t • v) = s * t * pairForm β u v := by
  unfold pairForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change β k l * (s * u k) * (t * v l) = s * t * (β k l * u k * v l)
  ring

theorem pairForm_zero_left (β : K → K → ℝ) (v : K → ℝ) : pairForm β 0 v = 0 := by
  have h := pairForm_smul β 0 v 0 1
  rwa [zero_smul, one_smul, zero_mul, zero_mul] at h

theorem pairForm_zero_right (β : K → K → ℝ) (u : K → ℝ) : pairForm β u 0 = 0 := by
  have h := pairForm_smul β u 0 1 0
  rwa [zero_smul, one_smul, mul_zero, zero_mul] at h

/-- **(1) `coupling_pairLeg`.** THE COUPLING IS THE SUM OVER THE SIX PAIRS of the bilinear forms of
    the legs of the two clusters. -/
theorem coupling_pairLeg (f : ∀ i, K → X i → ℝ) (b : Fin 6 → K → K → ℝ) (x : ∀ i, X i) :
    coupling (pairLeg f b) x =
      ∑ p, pairForm (b p) (fun k ↦ f (pairFst p) k (x (pairFst p)))
        fun l ↦ f (pairSnd p) l (x (pairSnd p)) := by
  unfold coupling pairForm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have e0 : ∀ i, i ≠ pairFst p ∧ i ≠ pairSnd p → pairLeg f b (p, k, l) i (x i) = 1 := fun i hi ↦
    (ite_eq_right hi.1).trans (ite_eq_right hi.2)
  have e1 : pairLeg f b (p, k, l) (pairFst p) (x (pairFst p)) =
      b p k l * f (pairFst p) k (x (pairFst p)) := ite_eq_left rfl
  have e2 : pairLeg f b (p, k, l) (pairSnd p) (x (pairSnd p)) =
      f (pairSnd p) l (x (pairSnd p)) :=
    (ite_eq_right (pairFst_ne_pairSnd p).symm).trans (ite_eq_left rfl)
  rw [Fintype.prod_eq_mul (pairFst p) (pairSnd p) (pairFst_ne_pairSnd p) e0, e1, e2]

end Pairs

/-! ## Section 2. The finite model of a function that sees two legs -/

section Model

variable {I K : Type*}

/-- **(2) `modelVec`.** The points of the model of one cluster: the zero vector, and for every
    current its vector and the opposite one. -/
def modelVec (c : I → K → ℝ) : Option (I × Bool) → K → ℝ
  | none => 0
  | some (j, true) => c j
  | some (j, false) => -c j

/-- **(2) `modelWeight`.** The weights of the model: for a cluster that is seen the weight of the
    current at its two points and minus twice the sum of the weights at zero; for another cluster
    the number one at zero. -/
def modelWeight [Fintype I] (seen : Prop) [Decidable seen] (α : I → ℝ) : Option (I × Bool) → ℝ
  | none => if seen then -2 * ∑ j, α j else 1
  | some (j, _) => if seen then α j else 0

/-- The legs of the model of the four clusters: the coordinates of its points. -/
def modelLeg (c : Fin 4 → I → K → ℝ) (i : Fin 4) (k : K) (o : Option (I × Bool)) : ℝ :=
  modelVec (c i) o k

/-- **(2) `signDiff`.** The second difference at the signs. -/
def signDiff (φ : ℝ → ℝ) : ℝ := φ 1 + φ (-1) - 2 * φ 0

variable [Fintype I] {seen : Prop} [Decidable seen]

theorem sum_modelWeight_seen (h : seen) (α : I → ℝ) (φ : Option (I × Bool) → ℝ) :
    ∑ o, modelWeight seen α o * φ o =
      ∑ j, α j * (φ (some (j, true)) + φ (some (j, false)) - 2 * φ none) := by
  have h0 : modelWeight seen α none = -2 * ∑ j, α j := ite_eq_left h
  have h1 : ∀ (j : I) (s : Bool), modelWeight seen α (some (j, s)) = α j := fun j s ↦ ite_eq_left h
  have h2 : ∑ j, α j * (φ (some (j, true)) + φ (some (j, false)) - 2 * φ none) =
      ∑ j, (α j * φ (some (j, true)) + α j * φ (some (j, false))) -
        (∑ j, α j) * (2 * φ none) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ p : I × Bool, modelWeight seen α (some p) * φ (some p) =
      ∑ j, (α j * φ (some (j, true)) + α j * φ (some (j, false))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool, h1, h1]
  rw [Fintype.sum_option, h0, h3, h2]
  ring

theorem sum_modelWeight_unseen (h : ¬seen) (α : I → ℝ) (φ : Option (I × Bool) → ℝ) :
    ∑ o, modelWeight seen α o * φ o = φ none := by
  have h0 : modelWeight seen α none = 1 := ite_eq_right h
  have h1 : ∀ p : I × Bool, modelWeight seen α (some p) * φ (some p) = 0 := fun p ↦ by
    obtain ⟨j, s⟩ := p
    have h2 : modelWeight seen α (some (j, s)) = 0 := ite_eq_right h
    rw [h2, zero_mul]
  rw [Fintype.sum_option, Finset.sum_eq_zero fun p _ ↦ h1 p, h0, one_mul, add_zero]

/-- **(2) `sum_model_seen`.** The model of a cluster that is seen takes the second difference along
    every current. -/
theorem sum_model_seen (h : seen) (α : I → ℝ) (c : I → K → ℝ) (ψ : (K → ℝ) → ℝ) :
    ∑ o, modelWeight seen α o * ψ (modelVec c o) = ∑ j, α j * signDiff fun y ↦ ψ (y • c j) := by
  rw [sum_modelWeight_seen h α fun o ↦ ψ (modelVec c o)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change α j * (ψ (c j) + ψ (-c j) - 2 * ψ 0) =
    α j * (ψ ((1 : ℝ) • c j) + ψ ((-1 : ℝ) • c j) - 2 * ψ ((0 : ℝ) • c j))
  rw [one_smul, neg_one_smul, zero_smul]

theorem signDiff_sum (α : I → ℝ) (φ : I → ℝ → ℝ) :
    signDiff (fun y ↦ ∑ j, α j * φ j y) = ∑ j, α j * signDiff (φ j) := by
  change ∑ j, α j * φ j 1 + ∑ j, α j * φ j (-1) - 2 * ∑ j, α j * φ j 0 =
    ∑ j, α j * (φ j 1 + φ j (-1) - 2 * φ j 0)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem signDiff_square (a : ℝ) :
    signDiff (fun y ↦ signDiff fun z ↦ (y * z * a) ^ 2) = 4 * a ^ 2 := by
  simp only [signDiff]
  ring

/-- **(2) `signDiff_four`.** THE FOUR SECOND DIFFERENCES OF THE FOURTH POWER of a form in four
    signs with one number for each of the six pairs: the three cycles through the four and the
    three products of two squares. -/
theorem signDiff_four (a b c d e f : ℝ) :
    signDiff (fun w ↦ signDiff fun x ↦ signDiff fun y ↦ signDiff fun z ↦
      (w * x * a + w * y * b + w * z * c + x * y * d + x * z * e + y * z * f) ^ 4) =
      16 * (24 * (a * d * f * c + a * e * f * b + b * d * e * c) +
        6 * (a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2)) := by
  have h1 : ∀ w x y : ℝ, signDiff (fun z ↦
      (w * x * a + w * y * b + w * z * c + x * y * d + x * z * e + y * z * f) ^ 4) =
        12 * (w * x * a + w * y * b + x * y * d) ^ 2 * (w * c + x * e + y * f) ^ 2 +
          2 * (w * c + x * e + y * f) ^ 4 := fun w x y ↦ by
    simp only [signDiff]
    ring
  have h2 : ∀ w x : ℝ, signDiff (fun y ↦
      12 * (w * x * a + w * y * b + x * y * d) ^ 2 * (w * c + x * e + y * f) ^ 2 +
        2 * (w * c + x * e + y * f) ^ 4) =
          24 * ((w * x * a) ^ 2 * f ^ 2 + (w * b + x * d) ^ 2 * (w * c + x * e) ^ 2 +
            4 * (w * x * a) * (w * b + x * d) * (w * c + x * e) * f +
              (w * b + x * d) ^ 2 * f ^ 2) + 24 * (w * c + x * e) ^ 2 * f ^ 2 + 4 * f ^ 4 :=
    fun w x ↦ by
      simp only [signDiff]
      ring
  have h3 : ∀ w : ℝ, signDiff (fun x ↦
      24 * ((w * x * a) ^ 2 * f ^ 2 + (w * b + x * d) ^ 2 * (w * c + x * e) ^ 2 +
        4 * (w * x * a) * (w * b + x * d) * (w * c + x * e) * f +
          (w * b + x * d) ^ 2 * f ^ 2) + 24 * (w * c + x * e) ^ 2 * f ^ 2 + 4 * f ^ 4) =
            48 * w ^ 2 * a ^ 2 * f ^ 2 + 48 * (w ^ 2 * b ^ 2 * e ^ 2 + w ^ 2 * c ^ 2 * d ^ 2 +
              4 * w ^ 2 * b * c * d * e + d ^ 2 * e ^ 2) +
                192 * w ^ 2 * a * f * (b * e + c * d) + 48 * d ^ 2 * f ^ 2 + 48 * e ^ 2 * f ^ 2 :=
    fun w ↦ by
      simp only [signDiff]
      ring
  simp only [h1, h2, h3]
  simp only [signDiff]
  ring

end Model

/-! ## Section 3. The response of a function to two legs, and the words that it sees -/

section Responses

variable {I K : Type*} [Fintype I]

/-- **(3) `Response`.** THE RESPONSE OF A FUNCTION OF ONE CLUSTER: its integrals against the number
    one and against every single leg are zero, and its integral against two legs is twice the sum
    over finitely many currents `j` of the weight `α j` times the two coordinates of the vector
    `c j`. So its integral against half the square of a field `h` of the legs is the quadratic form
    `∑ j, α j (h · c j)²`. -/
structure Response {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : K → Y → ℝ) (Z : Y → ℝ)
    (α : I → ℝ) (c : I → K → ℝ) : Prop where
  /-- the mean is zero -/
  zero : ∫ y, Z y ∂ν = 0
  /-- single legs are not seen -/
  one : ∀ k, ∫ y, Z y * f k y ∂ν = 0
  /-- the integral against two legs -/
  two : ∀ k l, ∫ y, Z y * (f k y * f l y) ∂ν = 2 * ∑ j, α j * (c j k * c j l)

section One

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : K → Y → ℝ} {Z : Y → ℝ} {α : I → ℝ}
  {c : I → K → ℝ}

theorem Response.word_zero (H : Response ν f Z α c) {m : ℕ} (hm : m < 2) (κ : Fin m → K) :
    ∫ y, Z y * ∏ j, f (κ j) y ∂ν = 0 := by
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)) H.zero
    exact (congrArg (Z y * ·) (Fin.prod_univ_zero _)).trans (mul_one _)
  · refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)) (H.one (κ 0))
    exact congrArg (Z y * ·) (Fin.prod_univ_one _)

/-- **(3) `Response.word`.** The function and its finite model have the same integrals against
    every product of at most two legs. -/
theorem Response.word (H : Response ν f Z α c) {seen : Prop} [Decidable seen] (h : seen) {m : ℕ}
    (hm : m ≤ 2) (κ : Fin m → K) :
    ∫ y, Z y * ∏ j, f (κ j) y ∂ν = ∑ o, modelWeight seen α o * ∏ j, modelVec c o (κ j) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Option (I × Bool) → ℝ, ∀ o, φ o = ∏ j, modelVec c o (κ j) :=
    ⟨_, fun _ ↦ rfl⟩
  have e : ∑ o, modelWeight seen α o * ∏ j, modelVec c o (κ j) =
      ∑ j, α j * (φ (some (j, true)) + φ (some (j, false)) - 2 * φ none) :=
    (Finset.sum_congr rfl fun o _ ↦ congrArg (modelWeight seen α o * ·) (hφ o).symm).trans
      (sum_modelWeight_seen h α φ)
  rw [e]
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · have v : ∀ o, φ o = 1 := fun o ↦ (hφ o).trans (Fin.prod_univ_zero _)
    rw [H.word_zero (by norm_num) κ]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [v, v, v]
    ring
  · have v : ∀ o, φ o = modelVec c o (κ 0) := fun o ↦ (hφ o).trans (Fin.prod_univ_one _)
    rw [H.word_zero (by norm_num) κ]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [v, v, v]
    change α j * (c j (κ 0) + -c j (κ 0) - 2 * 0) = 0
    ring
  · have v : ∀ o, φ o = modelVec c o (κ 0) * modelVec c o (κ 1) := fun o ↦
      (hφ o).trans (Fin.prod_univ_two _)
    have e2 : ∫ y, Z y * ∏ j, f (κ j) y ∂ν = ∫ y, Z y * (f (κ 0) y * f (κ 1) y) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        congrArg (Z y * ·) (Fin.prod_univ_two _))
    rw [e2, H.two (κ 0) (κ 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [v, v, v]
    change 2 * (α j * (c j (κ 0) * c j (κ 1))) =
      α j * (c j (κ 0) * c j (κ 1) + -c j (κ 0) * -c j (κ 1) - 2 * (0 * 0))
    ring

/-- **(3) `Response.abs_mean_sub_response_le`.** ONE CLUSTER IN THE SMALL FIELD `h` OF ITS LEGS:
    under a density within `η` of `c₀ exp (h · f)` the mean of the function is `c₀` times its
    response `∑ j, α j (h · c j)²` within `2 |c₀| ε³ + 3 η` times the integral of its modulus. -/
theorem Response.abs_mean_sub_response_le [Fintype K] (H : Response ν f Z α c)
    (hZm : Measurable Z) (hZ : Integrable Z ν) (hf : ∀ k, Measurable (f k)) {B : ℝ}
    (hB : ∀ k y, Z y ≠ 0 → |f k y| ≤ B) (h : K → ℝ) {w : Y → ℝ} (hw : Measurable w)
    {ε c₀ η : ℝ} (hη : 0 ≤ η) (hε : ε ≤ 1) (hE : ∀ y, Z y ≠ 0 → |∑ k, h k * f k y| ≤ ε)
    (hwE : ∀ y, Z y ≠ 0 → |w y - c₀ * Real.exp (∑ k, h k * f k y)| ≤
      η * Real.exp (∑ k, h k * f k y)) :
    |∫ y, Z y * w y ∂ν - c₀ * ∑ j, α j * (∑ k, h k * c j k) ^ 2| ≤
      (2 * |c₀| * ε ^ 3 + 3 * η) * ∫ y, |Z y| ∂ν := by
  have hE1 : Measurable fun y ↦ ∑ k, h k * f k y :=
    Finset.measurable_fun_sum _ fun k _ ↦ (hf k).const_mul (h k)
  have i1 : ∀ k, Integrable (fun y ↦ Z y * f k y) ν := fun k ↦ by
    have i := integrable_mul_word hZ (k := 1) (g := fun _ ↦ f k) (fun _ ↦ hf k)
      fun _ y hy ↦ hB k y hy
    exact i.congr (Filter.Eventually.of_forall fun y ↦
      congrArg (Z y * ·) (Fin.prod_univ_one _))
  have i2 : ∀ k l, Integrable (fun y ↦ Z y * (f k y * f l y)) ν := fun k l ↦ by
    have i := integrable_mul_word hZ (k := 2) (g := ![f k, f l])
      (fun j ↦ by
        fin_cases j
        · exact hf k
        · exact hf l) (B := B) fun j y hy ↦ by
          fin_cases j
          · exact hB k y hy
          · exact hB l y hy
    exact i.congr (Filter.Eventually.of_forall fun y ↦
      congrArg (Z y * ·) (Fin.prod_univ_two _))
  have z1 : ∫ y, Z y * ∑ k, h k * f k y ∂ν = 0 := by
    have e1 : ∫ y, Z y * ∑ k, h k * f k y ∂ν = ∫ y, ∑ k, h k * (Z y * f k y) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _))
    rw [e1, integral_finsetSum _ fun k _ ↦ (i1 k).const_mul (h k)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, H.one k, mul_zero]
  have z2 : ∫ y, Z y * (∑ k, h k * f k y) ^ 2 ∂ν = 2 * ∑ j, α j * (∑ k, h k * c j k) ^ 2 := by
    have e1 : ∫ y, Z y * (∑ k, h k * f k y) ^ 2 ∂ν =
        ∫ y, ∑ k, ∑ l, h k * h l * (Z y * (f k y * f l y)) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change Z y * (∑ k, h k * f k y) ^ 2 = ∑ k, ∑ l, h k * h l * (Z y * (f k y * f l y))
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have e2 : ∀ j, α j * (∑ k, h k * c j k) ^ 2 =
        ∑ k, ∑ l, h k * h l * (α j * (c j k * c j l)) := fun j ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [e1, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (i2 k l).const_mul (h k * h l), Finset.sum_congr rfl fun j _ ↦ e2 j, Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (i2 k l).const_mul (h k * h l), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, H.two k l, ← Finset.mul_sum]
    ring
  have k := abs_mean_in_field_sub_le hZm hZ hE1 hw hη hε hE hwE H.zero z1
  have e3 : (2 * ∑ j, α j * (∑ k, h k * c j k) ^ 2) / 2 = ∑ j, α j * (∑ k, h k * c j k) ^ 2 := by
    ring
  rwa [z2, e3] at k

end One

section Family

variable {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)] {ν : ∀ i, Measure (X i)}
  {f : ∀ i, K → X i → ℝ} {b : Fin 6 → K → K → ℝ} {Z : ∀ i, X i → ℝ} {α : Fin 4 → I → ℝ}
  {c : Fin 4 → I → K → ℝ}

theorem integral_word (μ : ∀ i, Measure (X i)) (f : ∀ i, K → X i → ℝ) (b : Fin 6 → K → K → ℝ)
    {n : ℕ} (s : Fin n → Fin 6 × K × K) (i : Fin 4) (Z : X i → ℝ) :
    ∫ y, Z y * ∏ j, pairLeg f b (s j) i y ∂μ i =
      (∏ j, legNum b (endWord (fun τ ↦ pairEnds τ i) s j) i) *
        ∫ y, Z y * ∏ j, f i (legIdx (endWord (fun τ ↦ pairEnds τ i) s j) i) y ∂μ i := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    (congrArg (Z y * ·) (prod_pairLeg s y)).trans (mul_left_comm _ _ _))

theorem sum_word (W : Option (I × Bool) → ℝ) (c : Fin 4 → I → K → ℝ) (b : Fin 6 → K → K → ℝ)
    {n : ℕ} (s : Fin n → Fin 6 × K × K) (i : Fin 4) :
    ∑ o, W o * ∏ j, pairLeg (modelLeg c) b (s j) i o =
      (∏ j, legNum b (endWord (fun τ ↦ pairEnds τ i) s j) i) *
        ∑ o, W o * ∏ j, modelVec (c i) o (legIdx (endWord (fun τ ↦ pairEnds τ i) s j) i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ ↦
    (congrArg (W o * ·) (prod_pairLeg (f := modelLeg c) s o)).trans (mul_left_comm _ _ _)

/-- **(3) `word_eq_model`.** On every word with at most two ends at the cluster the function and
    its model have the same value. -/
theorem word_eq_model {i : Fin 4} (HR : Response (ν i) (f i) (Z i) (α i) (c i)) {seen : Prop}
    [Decidable seen] (h : seen) (b : Fin 6 → K → K → ℝ) {n : ℕ} (s : Fin n → Fin 6 × K × K)
    (hs : ∑ j, pairEnds (s j) i ≤ 2) :
    ∫ y, Z i y * ∏ j, pairLeg f b (s j) i y ∂ν i =
      ∑ o, modelWeight seen (α i) o * ∏ j, pairLeg (modelLeg c) b (s j) i o := by
  refine (integral_word ν f b s i (Z i)).trans
    (Eq.trans ?_ (sum_word (modelWeight seen (α i)) c b s i).symm)
  exact congrArg ((∏ j, legNum b (endWord (fun τ ↦ pairEnds τ i) s j) i) * ·)
    (HR.word h ((card_endSet_le (fun τ ↦ pairEnds τ i) s).trans hs) _)

/-- **(3) `Response.unseen`.** Such a function does not see the words with fewer than two ends. -/
theorem Response.unseen {i : Fin 4} (HR : Response (ν i) (f i) (Z i) (α i) (c i))
    (b : Fin 6 → K → K → ℝ) :
    Unseen (ν i) (fun τ ↦ pairLeg f b τ i) (fun τ ↦ pairEnds τ i) 2 (Z i) := by
  intro n s hs
  refine (integral_word ν f b s i (Z i)).trans ?_
  rw [HR.word_zero ((card_endSet_le (fun τ ↦ pairEnds τ i) s).trans_lt hs), mul_zero]

end Family

end Responses

/-! ## Section 4. The terms of the orders two and four are those of the model -/

section Orders

/-- **(4) `sum_prod_mul_coupling_pow`.** The expansion in words over finite sets of fields. -/
theorem sum_prod_mul_coupling_pow {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    {A : ι → Type*} [∀ i, Fintype (A i)] (e : T → ∀ i, A i → ℝ) (W : ∀ i, A i → ℝ) (k : ℕ) :
    ∑ x : ∀ i, A i, (∏ i, W i (x i)) * coupling e x ^ k =
      ∑ s : Fin k → T, ∏ i, ∑ y, W i y * ∏ j, e (s j) i y := by
  rw [Finset.sum_congr rfl fun x _ ↦ prod_mul_coupling_pow e W k x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **(4) `ends_of_word`.** A word of as many terms as `S` has clusters that gives every cluster of
    `S` two ends gives it exactly two, and the other clusters none. -/
theorem ends_of_word {K : Type*} {S : Finset (Fin 4)} {n : ℕ} (hS : S.card = n)
    (s : Fin n → Fin 6 × K × K) (h : ∀ i ∈ S, 2 ≤ ∑ j, pairEnds (s j) i) :
    (∀ i ∈ S, ∑ j, pairEnds (s j) i ≤ 2) ∧ ∀ i, i ∉ S → ∑ j, pairEnds (s j) i = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : Fin 4 → ℕ, ∀ i, D i = ∑ j, pairEnds (s j) i := ⟨_, fun _ ↦ rfl⟩
  have tot : ∑ i, D i = 2 * n := by
    calc ∑ i, D i = ∑ i, ∑ j, pairEnds (s j) i := Finset.sum_congr rfl fun i _ ↦ hD i
      _ = ∑ j, ∑ i, pairEnds (s j) i := Finset.sum_comm
      _ = ∑ _j : Fin n, 2 := Finset.sum_congr rfl fun j _ ↦ sum_pairEnds (s j)
      _ = 2 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have low : ∀ U ⊆ S, 2 * U.card ≤ ∑ i ∈ U, D i := fun U hU ↦ by
    calc 2 * U.card = ∑ _i ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ U, D i := Finset.sum_le_sum fun i hi ↦ (h i (hU hi)).trans (hD i).ge
  have hsplit : ∑ i ∈ S, D i + ∑ i ∈ Sᶜ, D i = ∑ i, D i := Finset.sum_add_sum_compl S D
  have hlow := low S (Finset.Subset.refl S)
  constructor
  · intro i hi
    have e1 : D i + ∑ x ∈ S.erase i, D x = ∑ x ∈ S, D x := Finset.add_sum_erase S D hi
    have e2 := low (S.erase i) (Finset.erase_subset i S)
    have e3 : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    rw [← hD i]
    omega
  · intro i hi
    have e1 : D i ≤ ∑ x ∈ Sᶜ, D x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_compl.mpr hi)
    rw [← hD i]
    omega

variable {I K : Type*} [Fintype I] {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)]
  {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)] {N : ∀ i, Set (X i)}
  {f : ∀ i, K → X i → ℝ} {b : Fin 6 → K → K → ℝ} {Z : ∀ i, X i → ℝ} {α : Fin 4 → I → ℝ}
  {c : Fin 4 → I → K → ℝ} {ε : ℝ}

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- **(4) `prod_words_eq`.** On every word of as many terms as `S` has clusters the product over
    the clusters of the integrals is the product of the sums of the models. -/
theorem prod_words_eq [Fintype K] (HL : NearLegs ν N (pairLeg f b) ε) {S : Finset (Fin 4)}
    (HR : ∀ i ∈ S, Response (ν i) (f i) (Z i) (α i) (c i)) {n : ℕ} (hS : S.card = n)
    (s : Fin n → Fin 6 × K × K) :
    ∏ i, ∫ y, onSet N S Z i y * ∏ j, pairLeg f b (s j) i y ∂ν i =
      ∏ i, ∑ o, modelWeight (i ∈ S) (α i) o * ∏ j, pairLeg (modelLeg c) b (s j) i o := by
  by_cases h : ∀ i ∈ S, 2 ≤ ∑ j, pairEnds (s j) i
  · obtain ⟨h1, h2⟩ := ends_of_word hS s h
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rw [onSet_of_mem hi]
      exact word_eq_model (HR i hi) hi b s (h1 i hi)
    · have h3 : ∀ j, pairEnds (s j) i = 0 := fun j ↦
        Finset.sum_eq_zero_iff.mp (h2 i hi) j (Finset.mem_univ j)
      have e1 : ∫ y, onSet N S Z i y * ∏ j, pairLeg f b (s j) i y ∂ν i = 1 := by
        have e2 : ∫ y, onSet N S Z i y * ∏ j, pairLeg f b (s j) i y ∂ν i =
            ∫ y, (N i).indicator (1 : X i → ℝ) y ∂ν i := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          have e3 : ∏ j, pairLeg f b (s j) i y = 1 :=
            Finset.prod_eq_one fun j _ ↦ pairLeg_of_no_end (h3 j) y
          change onSet N S Z i y * ∏ j, pairLeg f b (s j) i y = (N i).indicator (1 : X i → ℝ) y
          rw [e3, mul_one, onSet_of_not_mem hi]
        exact e2.trans ((integral_indicator_one (HL.near_meas i)).trans (HL.full i))
      rw [e1]
      refine Eq.symm ((sum_modelWeight_unseen hi (α i)
        fun o ↦ ∏ j, pairLeg (modelLeg c) b (s j) i o).trans ?_)
      exact Finset.prod_eq_one fun j _ ↦ pairLeg_of_no_end (h3 j) _
  · push Not at h
    obtain ⟨i, hi, h1⟩ := h
    have z1 : ∫ y, onSet N S Z i y * ∏ j, pairLeg f b (s j) i y ∂ν i = 0 := by
      rw [onSet_of_mem hi]
      exact (HR i hi).unseen b n s h1
    have z2 : ∑ o, modelWeight (i ∈ S) (α i) o * ∏ j, pairLeg (modelLeg c) b (s j) i o = 0 :=
      (word_eq_model (HR i hi) hi b s (le_of_lt h1)).symm.trans ((HR i hi).unseen b n s h1)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) z1, Finset.prod_eq_zero (Finset.mem_univ i) z2]

/-- **(4) `orderTerm_eq_model`.** THE TERM OF THE LOWEST ORDER THAT IS SEEN IS THAT OF THE MODEL:
    for functions with the responses `α i`, `c i` the term of the order `n`, `n` the number of the
    clusters of `S`, is a finite sum over the points of the models. -/
theorem orderTerm_eq_model [Fintype K] (HL : NearLegs ν N (pairLeg f b) ε) {S : Finset (Fin 4)}
    (HZ : ∀ i ∈ S,
      NearFun (ν i) (N i) (fun τ ↦ pairLeg f b τ i) (fun τ ↦ pairEnds τ i) 2 (Z i))
    (HR : ∀ i ∈ S, Response (ν i) (f i) (Z i) (α i) (c i)) {n : ℕ} (hS : S.card = n) :
    orderTerm ν N (pairLeg f b) S Z n =
      (∑ x : Fin 4 → Option (I × Bool), (∏ i, modelWeight (i ∈ S) (α i) (x i)) *
        coupling (pairLeg (modelLeg c) b) x ^ n) / n.factorial := by
  obtain ⟨B, hB⟩ := HL.leg_bdd
  have h1 := integral_prod_mul_coupling_pow HL.leg_meas
    (fun i ↦ onSet_int (d := pairEnds) (t := fun _ ↦ 2) HL.near_meas HZ i) (B := B)
    (fun τ i y hy ↦ hB τ i y (by
      by_contra h
      exact hy (onSet_off (d := pairEnds) (t := fun _ ↦ 2) HZ h))) n
  have h2 := sum_prod_mul_coupling_pow (pairLeg (modelLeg c) b)
    (fun i ↦ modelWeight (i ∈ S) (α i)) n
  unfold orderTerm
  rw [h1, h2, Finset.sum_congr rfl fun s _ ↦ prod_words_eq HL HR hS s]

end Orders

/-! ## Section 5. The values of the model -/

section Values

variable {I K : Type*} [Fintype I]

/-- **(5) `curSum`.** The weighted sum of a function of the currents of one cluster. -/
def curSum (α φ : I → ℝ) : ℝ := ∑ j, α j * φ j

theorem curSum_congr {α φ ψ : I → ℝ} (h : ∀ j, φ j = ψ j) : curSum α φ = curSum α ψ :=
  congrArg (curSum α) (funext h)

theorem curSum_mul_left (α φ : I → ℝ) (r : ℝ) :
    curSum α (fun j ↦ r * φ j) = r * curSum α φ := by
  unfold curSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

theorem curSum_mul_right (α φ : I → ℝ) (r : ℝ) :
    curSum α (fun j ↦ φ j * r) = curSum α φ * r := by
  unfold curSum
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

theorem curSum_add (α φ ψ : I → ℝ) :
    curSum α (fun j ↦ φ j + ψ j) = curSum α φ + curSum α ψ := by
  unfold curSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _

theorem signDiff_curSum (α : I → ℝ) (φ : I → ℝ → ℝ) :
    signDiff (fun y ↦ curSum α fun j ↦ φ j y) = curSum α fun j ↦ signDiff (φ j) :=
  signDiff_sum α φ

/-- **(5) `fourSum`.** The weighted sum of a function of four currents, one of every cluster. -/
def fourSum (α : Fin 4 → I → ℝ) (φ : I → I → I → I → ℝ) : ℝ :=
  curSum (α 0) fun j₀ ↦ curSum (α 1) fun j₁ ↦ curSum (α 2) fun j₂ ↦ curSum (α 3) fun j₃ ↦
    φ j₀ j₁ j₂ j₃

theorem fourSum_congr {α : Fin 4 → I → ℝ} {φ ψ : I → I → I → I → ℝ}
    (h : ∀ j₀ j₁ j₂ j₃, φ j₀ j₁ j₂ j₃ = ψ j₀ j₁ j₂ j₃) : fourSum α φ = fourSum α ψ :=
  congrArg (fourSum α) (funext fun j₀ ↦ funext fun j₁ ↦ funext fun j₂ ↦ funext fun j₃ ↦
    h j₀ j₁ j₂ j₃)

theorem fourSum_lin (α : Fin 4 → I → ℝ) (φ φ₁ φ₂ φ₃ : I → I → I → I → ℝ) (r : ℝ) :
    fourSum α (fun j₀ j₁ j₂ j₃ ↦ r * (φ j₀ j₁ j₂ j₃ + φ₁ j₀ j₁ j₂ j₃ + φ₂ j₀ j₁ j₂ j₃ +
      φ₃ j₀ j₁ j₂ j₃)) =
        r * (fourSum α φ + fourSum α φ₁ + fourSum α φ₂ + fourSum α φ₃) := by
  simp only [fourSum, curSum_mul_left, curSum_add]

/-- **(5) `fourSum_pairs`.** A sum over four currents of a product over two pairs is the product of
    two sums. -/
theorem fourSum_pairs (α : Fin 4 → I → ℝ) (A B : I → I → ℝ) :
    fourSum α (fun j₀ j₁ j₂ j₃ ↦ A j₀ j₁ * B j₂ j₃) =
        (curSum (α 0) fun j₀ ↦ curSum (α 1) fun j₁ ↦ A j₀ j₁) *
          (curSum (α 2) fun j₂ ↦ curSum (α 3) fun j₃ ↦ B j₂ j₃) ∧
      fourSum α (fun j₀ j₁ j₂ j₃ ↦ A j₀ j₂ * B j₁ j₃) =
        (curSum (α 0) fun j₀ ↦ curSum (α 2) fun j₂ ↦ A j₀ j₂) *
          (curSum (α 1) fun j₁ ↦ curSum (α 3) fun j₃ ↦ B j₁ j₃) ∧
      fourSum α (fun j₀ j₁ j₂ j₃ ↦ A j₀ j₃ * B j₁ j₂) =
        (curSum (α 0) fun j₀ ↦ curSum (α 3) fun j₃ ↦ A j₀ j₃) *
          curSum (α 1) fun j₁ ↦ curSum (α 2) fun j₂ ↦ B j₁ j₂ :=
  ⟨by simp only [fourSum, curSum_mul_left, curSum_mul_right],
    by simp only [fourSum, curSum_mul_left, curSum_mul_right],
    by simp only [fourSum, curSum_mul_left, curSum_mul_right]⟩

/-- **(5) `pairCycles`.** The three cycles through four currents, from the numbers `G p` of the six
    pairs of clusters. -/
def pairCycles (G : Fin 6 → I → I → ℝ) (j₀ j₁ j₂ j₃ : I) : ℝ :=
  G 0 j₀ j₁ * G 3 j₁ j₂ * G 5 j₂ j₃ * G 2 j₀ j₃ + G 0 j₀ j₁ * G 4 j₁ j₃ * G 5 j₂ j₃ * G 1 j₀ j₂ +
    G 1 j₀ j₂ * G 3 j₁ j₂ * G 4 j₁ j₃ * G 2 j₀ j₃

/-- The products of the squares of two pairs. -/
def pairSquares (G : Fin 6 → I → I → ℝ) (j₀ j₁ j₂ j₃ : I) : ℝ :=
  G 0 j₀ j₁ ^ 2 * G 5 j₂ j₃ ^ 2 + G 1 j₀ j₂ ^ 2 * G 4 j₁ j₃ ^ 2 + G 2 j₀ j₃ ^ 2 * G 3 j₁ j₂ ^ 2

/-- **(5) `clusterSum`.** The sum of a function over the points of the model of one cluster. -/
def clusterSum (seen : Prop) [Decidable seen] (α : I → ℝ) (c : I → K → ℝ) (ψ : (K → ℝ) → ℝ) : ℝ :=
  ∑ o, modelWeight seen α o * ψ (modelVec c o)

theorem clusterSum_seen {s : Prop} [Decidable s] (h : s) (α : I → ℝ) (c : I → K → ℝ)
    (ψ : (K → ℝ) → ℝ) :
    clusterSum s α c ψ = curSum α fun j ↦ signDiff fun y ↦ ψ (y • c j) :=
  sum_model_seen h α c ψ

theorem clusterSum_unseen {s : Prop} [Decidable s] (h : ¬s) (α : I → ℝ) (c : I → K → ℝ)
    (ψ : (K → ℝ) → ℝ) : clusterSum s α c ψ = ψ 0 :=
  sum_modelWeight_unseen h α fun o ↦ ψ (modelVec c o)

/-- Four values as a function on the four places. -/
def fourEquiv (A : Type*) : A × A × A × A ≃ (Fin 4 → A) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

theorem sum_fin_four {A : Type*} [Fintype A] (g : (Fin 4 → A) → ℝ) :
    ∑ x, g x = ∑ x₀, ∑ x₁, ∑ x₂, ∑ x₃, g ![x₀, x₁, x₂, x₃] := by
  have h : ∑ q : A × A × A × A, g (fourEquiv A q) = ∑ x, g x := Equiv.sum_comp (fourEquiv A) g
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- **(5) `sum_model_four`.** The sum over the points of the four models is four sums, one after
    the other. -/
theorem sum_model_four (S : Finset (Fin 4)) (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ)
    (Ψ : (Fin 4 → K → ℝ) → ℝ) :
    ∑ x : Fin 4 → Option (I × Bool), (∏ i, modelWeight (i ∈ S) (α i) (x i)) *
        Ψ (fun i ↦ modelVec (c i) (x i)) =
      clusterSum (0 ∈ S) (α 0) (c 0) fun u₀ ↦ clusterSum (1 ∈ S) (α 1) (c 1) fun u₁ ↦
        clusterSum (2 ∈ S) (α 2) (c 2) fun u₂ ↦ clusterSum (3 ∈ S) (α 3) (c 3) fun u₃ ↦
          Ψ ![u₀, u₁, u₂, u₃] := by
  rw [sum_fin_four]
  unfold clusterSum
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
    Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
  have e1 : (fun i ↦ modelVec (c i) ((![x₀, x₁, x₂, x₃] : Fin 4 → Option (I × Bool)) i)) =
      ![modelVec (c 0) x₀, modelVec (c 1) x₁, modelVec (c 2) x₂, modelVec (c 3) x₃] := by
    funext i
    fin_cases i <;> rfl
  have e2 : ∏ i, modelWeight (i ∈ S) (α i)
      ((![x₀, x₁, x₂, x₃] : Fin 4 → Option (I × Bool)) i) =
        modelWeight (0 ∈ S) (α 0) x₀ * modelWeight (1 ∈ S) (α 1) x₁ *
          modelWeight (2 ∈ S) (α 2) x₂ * modelWeight (3 ∈ S) (α 3) x₃ := Fin.prod_univ_four _
  rw [e1, e2]
  ring

/-- **(5) `clusterSum_four`.** Four clusters that are all seen: four second differences for every
    four currents. -/
theorem clusterSum_four {s₀ s₁ s₂ s₃ : Prop} [Decidable s₀] [Decidable s₁] [Decidable s₂]
    [Decidable s₃] (h₀ : s₀) (h₁ : s₁) (h₂ : s₂) (h₃ : s₃) (α₀ α₁ α₂ α₃ : I → ℝ)
    (c₀ c₁ c₂ c₃ : I → K → ℝ) (F : (K → ℝ) → (K → ℝ) → (K → ℝ) → (K → ℝ) → ℝ) :
    (clusterSum s₀ α₀ c₀ fun u₀ ↦ clusterSum s₁ α₁ c₁ fun u₁ ↦ clusterSum s₂ α₂ c₂ fun u₂ ↦
      clusterSum s₃ α₃ c₃ fun u₃ ↦ F u₀ u₁ u₂ u₃) =
      curSum α₀ fun j₀ ↦ curSum α₁ fun j₁ ↦ curSum α₂ fun j₂ ↦ curSum α₃ fun j₃ ↦
        signDiff fun w ↦ signDiff fun x ↦ signDiff fun y ↦ signDiff fun z ↦
          F (w • c₀ j₀) (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃) := by
  have e3 : ∀ u₀ u₁ u₂ : K → ℝ, (clusterSum s₃ α₃ c₃ fun u₃ ↦ F u₀ u₁ u₂ u₃) =
      curSum α₃ fun j₃ ↦ signDiff fun z ↦ F u₀ u₁ u₂ (z • c₃ j₃) := fun u₀ u₁ u₂ ↦
    clusterSum_seen h₃ α₃ c₃ fun u₃ ↦ F u₀ u₁ u₂ u₃
  have e2 : ∀ u₀ u₁ : K → ℝ, (clusterSum s₂ α₂ c₂ fun u₂ ↦ clusterSum s₃ α₃ c₃ fun u₃ ↦
      F u₀ u₁ u₂ u₃) = curSum α₂ fun j₂ ↦ curSum α₃ fun j₃ ↦ signDiff fun y ↦ signDiff fun z ↦
        F u₀ u₁ (y • c₂ j₂) (z • c₃ j₃) := fun u₀ u₁ ↦ by
    refine (clusterSum_seen h₂ α₂ c₂ _).trans (curSum_congr fun j₂ ↦ ?_)
    refine (congrArg signDiff (funext fun y ↦ e3 u₀ u₁ (y • c₂ j₂))).trans ?_
    exact signDiff_curSum α₃ fun j₃ y ↦ signDiff fun z ↦ F u₀ u₁ (y • c₂ j₂) (z • c₃ j₃)
  have e1 : ∀ u₀ : K → ℝ, (clusterSum s₁ α₁ c₁ fun u₁ ↦ clusterSum s₂ α₂ c₂ fun u₂ ↦
      clusterSum s₃ α₃ c₃ fun u₃ ↦ F u₀ u₁ u₂ u₃) = curSum α₁ fun j₁ ↦ curSum α₂ fun j₂ ↦
        curSum α₃ fun j₃ ↦ signDiff fun x ↦ signDiff fun y ↦ signDiff fun z ↦
          F u₀ (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃) := fun u₀ ↦ by
    refine (clusterSum_seen h₁ α₁ c₁ _).trans (curSum_congr fun j₁ ↦ ?_)
    refine (congrArg signDiff (funext fun x ↦ e2 u₀ (x • c₁ j₁))).trans ?_
    refine (signDiff_curSum α₂ fun j₂ x ↦ curSum α₃ fun j₃ ↦ signDiff fun y ↦ signDiff fun z ↦
      F u₀ (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃)).trans (curSum_congr fun j₂ ↦ ?_)
    exact signDiff_curSum α₃ fun j₃ x ↦ signDiff fun y ↦ signDiff fun z ↦
      F u₀ (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃)
  refine (clusterSum_seen h₀ α₀ c₀ _).trans (curSum_congr fun j₀ ↦ ?_)
  refine (congrArg signDiff (funext fun w ↦ e1 (w • c₀ j₀))).trans ?_
  refine (signDiff_curSum α₁ fun j₁ w ↦ curSum α₂ fun j₂ ↦ curSum α₃ fun j₃ ↦ signDiff fun x ↦
    signDiff fun y ↦ signDiff fun z ↦
      F (w • c₀ j₀) (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃)).trans (curSum_congr fun j₁ ↦ ?_)
  refine (signDiff_curSum α₂ fun j₂ w ↦ curSum α₃ fun j₃ ↦ signDiff fun x ↦ signDiff fun y ↦
    signDiff fun z ↦ F (w • c₀ j₀) (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃)).trans
      (curSum_congr fun j₂ ↦ ?_)
  exact signDiff_curSum α₃ fun j₃ w ↦ signDiff fun x ↦ signDiff fun y ↦ signDiff fun z ↦
    F (w • c₀ j₀) (x • c₁ j₁) (y • c₂ j₂) (z • c₃ j₃)

variable [Fintype K]

/-- Two clusters that are seen and the square of one bilinear form. -/
theorem clusterSum_two {s t : Prop} [Decidable s] [Decidable t] (hs : s) (ht : t) (α α' : I → ℝ)
    (c c' : I → K → ℝ) (β : K → K → ℝ) :
    (clusterSum s α c fun u ↦ clusterSum t α' c' fun v ↦ pairForm β u v ^ 2) =
      curSum α fun j ↦ curSum α' fun l ↦ 4 * pairForm β (c j) (c' l) ^ 2 := by
  have e : ∀ u : K → ℝ, (clusterSum t α' c' fun v ↦ pairForm β u v ^ 2) =
      curSum α' fun l ↦ signDiff fun z ↦ pairForm β u (z • c' l) ^ 2 := fun u ↦
    clusterSum_seen ht α' c' fun v ↦ pairForm β u v ^ 2
  refine (clusterSum_seen hs α c _).trans (curSum_congr fun j ↦ ?_)
  refine (congrArg signDiff (funext fun y ↦ e (y • c j))).trans ?_
  refine (signDiff_curSum α' fun l y ↦ signDiff fun z ↦
    pairForm β (y • c j) (z • c' l) ^ 2).trans (curSum_congr fun l ↦ ?_)
  simp only [pairForm_smul]
  exact signDiff_square _

/-- **(5) `pairSum`.** The sum over the six pairs of the bilinear forms of four vectors of legs. -/
def pairSum (b : Fin 6 → K → K → ℝ) (u : Fin 4 → K → ℝ) : ℝ :=
  ∑ p, pairForm (b p) (u (pairFst p)) (u (pairSnd p))

theorem pairSum_vec (b : Fin 6 → K → K → ℝ) (u₀ u₁ u₂ u₃ : K → ℝ) :
    pairSum b ![u₀, u₁, u₂, u₃] = pairForm (b 0) u₀ u₁ + pairForm (b 1) u₀ u₂ +
      pairForm (b 2) u₀ u₃ + pairForm (b 3) u₁ u₂ + pairForm (b 4) u₁ u₃ + pairForm (b 5) u₂ u₃ :=
  Fin.sum_univ_six _

/-- **(5) `pairEntry`.** The number of two currents of the two clusters of a pair: the bilinear
    form of the pair at their vectors. -/
def pairEntry (b : Fin 6 → K → K → ℝ) (c : Fin 4 → I → K → ℝ) (p : Fin 6) (j l : I) : ℝ :=
  pairForm (b p) (c (pairFst p) j) (c (pairSnd p) l)

/-- The coupling of the pairs at a configuration of the four clusters. -/
theorem coupling_eq_pairSum {X : Fin 4 → Type*} (f : ∀ i, K → X i → ℝ) (b : Fin 6 → K → K → ℝ)
    (x : ∀ i, X i) : coupling (pairLeg f b) x = pairSum b fun i k ↦ f i k (x i) :=
  coupling_pairLeg f b x

theorem sum_model_coupling (S : Finset (Fin 4)) (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ)
    (b : Fin 6 → K → K → ℝ) (n : ℕ) :
    ∑ x : Fin 4 → Option (I × Bool), (∏ i, modelWeight (i ∈ S) (α i) (x i)) *
        coupling (pairLeg (modelLeg c) b) x ^ n =
      clusterSum (0 ∈ S) (α 0) (c 0) fun u₀ ↦ clusterSum (1 ∈ S) (α 1) (c 1) fun u₁ ↦
        clusterSum (2 ∈ S) (α 2) (c 2) fun u₂ ↦ clusterSum (3 ∈ S) (α 3) (c 3) fun u₃ ↦
          (pairForm (b 0) u₀ u₁ + pairForm (b 1) u₀ u₂ + pairForm (b 2) u₀ u₃ +
            pairForm (b 3) u₁ u₂ + pairForm (b 4) u₁ u₃ + pairForm (b 5) u₂ u₃) ^ n := by
  have h := sum_model_four S α c fun u ↦ pairSum b u ^ n
  simp only [pairSum_vec] at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) h
  exact congrArg (fun z ↦ (∏ i, modelWeight (i ∈ S) (α i) (x i)) * z ^ n)
    (coupling_eq_pairSum (modelLeg c) b x)

/-- **(5) `sum_model_pair`.** The model of two clusters at the second power of the coupling. -/
theorem sum_model_pair {S : Finset (Fin 4)} (p : Fin 6) (hS : S = {pairFst p, pairSnd p})
    (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ) (b : Fin 6 → K → K → ℝ) :
    ∑ x : Fin 4 → Option (I × Bool), (∏ i, modelWeight (i ∈ S) (α i) (x i)) *
        coupling (pairLeg (modelLeg c) b) x ^ 2 =
      curSum (α (pairFst p)) fun j ↦ curSum (α (pairSnd p)) fun l ↦
        4 * pairEntry b c p j l ^ 2 := by
  rw [sum_model_coupling]
  match p, hS with
  | 0, hS =>
    have ha : (0 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hb : (1 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hu : (2 : Fin 4) ∉ S := by
      rw [hS]
      decide
    have hv : (3 : Fin 4) ∉ S := by
      rw [hS]
      decide
    simp only [clusterSum_unseen hu, clusterSum_unseen hv, pairForm_zero_right, add_zero]
    exact clusterSum_two ha hb (α 0) (α 1) (c 0) (c 1) (b 0)
  | 1, hS =>
    have ha : (0 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hb : (2 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hu : (1 : Fin 4) ∉ S := by
      rw [hS]
      decide
    have hv : (3 : Fin 4) ∉ S := by
      rw [hS]
      decide
    simp only [clusterSum_unseen hu, clusterSum_unseen hv, pairForm_zero_left, pairForm_zero_right,
      add_zero, zero_add]
    exact clusterSum_two ha hb (α 0) (α 2) (c 0) (c 2) (b 1)
  | 2, hS =>
    have ha : (0 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hb : (3 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hu : (1 : Fin 4) ∉ S := by
      rw [hS]
      decide
    have hv : (2 : Fin 4) ∉ S := by
      rw [hS]
      decide
    simp only [clusterSum_unseen hu, clusterSum_unseen hv, pairForm_zero_left, pairForm_zero_right,
      add_zero, zero_add]
    exact clusterSum_two ha hb (α 0) (α 3) (c 0) (c 3) (b 2)
  | 3, hS =>
    have ha : (1 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hb : (2 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hu : (0 : Fin 4) ∉ S := by
      rw [hS]
      decide
    have hv : (3 : Fin 4) ∉ S := by
      rw [hS]
      decide
    simp only [clusterSum_unseen hu, clusterSum_unseen hv, pairForm_zero_left, pairForm_zero_right,
      add_zero, zero_add]
    exact clusterSum_two ha hb (α 1) (α 2) (c 1) (c 2) (b 3)
  | 4, hS =>
    have ha : (1 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hb : (3 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hu : (0 : Fin 4) ∉ S := by
      rw [hS]
      decide
    have hv : (2 : Fin 4) ∉ S := by
      rw [hS]
      decide
    simp only [clusterSum_unseen hu, clusterSum_unseen hv, pairForm_zero_left, pairForm_zero_right,
      add_zero, zero_add]
    exact clusterSum_two ha hb (α 1) (α 3) (c 1) (c 3) (b 4)
  | 5, hS =>
    have ha : (2 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hb : (3 : Fin 4) ∈ S := by
      rw [hS]
      decide
    have hu : (0 : Fin 4) ∉ S := by
      rw [hS]
      decide
    have hv : (1 : Fin 4) ∉ S := by
      rw [hS]
      decide
    simp only [clusterSum_unseen hu, clusterSum_unseen hv, pairForm_zero_left, pairForm_zero_right,
      add_zero, zero_add]
    exact clusterSum_two ha hb (α 2) (α 3) (c 2) (c 3) (b 5)

/-- **(5) `sum_model_all`.** The model of all four clusters at the fourth power of the coupling:
    for every four currents the three cycles and the three products of two squares. -/
theorem sum_model_all (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ) (b : Fin 6 → K → K → ℝ) :
    ∑ x : Fin 4 → Option (I × Bool),
        (∏ i, modelWeight (i ∈ ({0, 1, 2, 3} : Finset (Fin 4))) (α i) (x i)) *
          coupling (pairLeg (modelLeg c) b) x ^ 4 =
      fourSum α fun j₀ j₁ j₂ j₃ ↦ 16 * (24 * pairCycles (pairEntry b c) j₀ j₁ j₂ j₃ +
        6 * pairSquares (pairEntry b c) j₀ j₁ j₂ j₃) := by
  rw [sum_model_coupling]
  refine (clusterSum_four (by decide) (by decide) (by decide) (by decide) (α 0) (α 1) (α 2) (α 3)
    (c 0) (c 1) (c 2) (c 3) fun u₀ u₁ u₂ u₃ ↦
      (pairForm (b 0) u₀ u₁ + pairForm (b 1) u₀ u₂ + pairForm (b 2) u₀ u₃ +
        pairForm (b 3) u₁ u₂ + pairForm (b 4) u₁ u₃ + pairForm (b 5) u₂ u₃) ^ 4).trans ?_
  refine curSum_congr fun j₀ ↦ curSum_congr fun j₁ ↦ curSum_congr fun j₂ ↦ curSum_congr fun j₃ ↦ ?_
  simp only [pairForm_smul]
  exact signDiff_four _ _ _ _ _ _

end Values

/-! ## Section 6. The covariance and the fourth cumulant through the responses -/

section Result

variable {I K : Type*} [Fintype I] [Fintype K]

/-- **(6) `pairNum`.** The numbers of the six pairs from the numbers of all pairs of clusters. -/
def pairNum (β : Fin 4 → Fin 4 → K → K → ℝ) (p : Fin 6) : K → K → ℝ := β (pairFst p) (pairSnd p)

/-- **(6) `currentNum`.** THE NUMBER OF TWO CURRENTS, `i = (a, j)` of the cluster `a` and
    `i' = (a', j')` of the cluster `a'`: the coupling of the two clusters at their vectors. -/
def currentNum (β : Fin 4 → Fin 4 → K → K → ℝ) (c : Fin 4 → I → K → ℝ) (i i' : Fin 4 × I) : ℝ :=
  pairForm (β i.1 i'.1) (c i.1 i.2) (c i'.1 i'.2)

/-- **(6) `clusterSet`.** The currents of one cluster. -/
def clusterSet (I : Type*) [Fintype I] (a : Fin 4) : Finset (Fin 4 × I) :=
  {a} ×ˢ Finset.univ

theorem sum_clusterSet (a : Fin 4) (α : I → ℝ) (F : Fin 4 × I → ℝ) :
    ∑ i ∈ clusterSet I a, α i.2 * F i = curSum α fun j ↦ F (a, j) := by
  unfold clusterSet curSum
  rw [Finset.sum_product, Finset.sum_singleton]

variable {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)] {ν : ∀ i, Measure (X i)}
  {N : ∀ i, Set (X i)} {f : ∀ i, K → X i → ℝ} {b : Fin 6 → K → K → ℝ} {Z : ∀ i, X i → ℝ}
  {α : Fin 4 → I → ℝ} {c : Fin 4 → I → K → ℝ} {w : (∀ i, X i) → ℝ} {c₀ ε η σ : ℝ}

omit [Fintype K] in
/-- **(6) `nearFun_of_response`.** A function of one cluster with a response, on its near set. -/
theorem nearFun_of_response {i : Fin 4} (hm : Measurable (Z i)) (hi : Integrable (Z i) (ν i))
    (hoff : ∀ y, y ∉ N i → Z i y = 0) (hsize : ∫ y, |Z i y| ∂ν i ≤ 1)
    (HR : Response (ν i) (f i) (Z i) (α i) (c i)) (b : Fin 6 → K → K → ℝ) :
    NearFun (ν i) (N i) (fun τ ↦ pairLeg f b τ i) (fun τ ↦ pairEnds τ i) 2 (Z i) :=
  ⟨hm, hi, hoff, HR.unseen b, hsize⟩

/-- **(6) `clusterLaw_of_pairs`.** A LAW WITH A DENSITY NEAR THE EXPONENTIAL OF THE SIX BILINEAR
    FORMS OF THE LEGS: legs that are measurable and bounded on the near sets, a sum of the six
    forms at most `ε ≤ 1 / 8` there, the density within the relative error `η`, the mass `σ`. -/
theorem clusterLaw_of_pairs (hN : ∀ i, MeasurableSet (N i)) (hfull : ∀ i, (ν i).real (N i) = 1)
    (hf : ∀ i k, Measurable (f i k)) {B : ℝ} (hB : ∀ i k, ∀ y ∈ N i, |f i k y| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hη : 0 ≤ η) (hr : 3 * η + σ ≤ 1 / 2)
    (hE : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) → |pairSum b fun i k ↦ f i k (x i)| ≤ ε)
    (hw : Measurable w) (hoff : ∀ x : ∀ i, X i, (∃ i, x i ∉ N i) → w x = 0)
    (hnear : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) →
      |w x - c₀ * Real.exp (pairSum b fun i k ↦ f i k (x i))| ≤
        η * Real.exp (pairSum b fun i k ↦ f i k (x i)))
    (hmass : |∫ x, w x ∂Measure.pi ν - 1| ≤ σ) :
    ClusterLaw ν N (pairLeg f b) pairEnds w c₀ ε η σ := by
  have hM : ∀ τ : Fin 6 × K × K, |b τ.1 τ.2.1 τ.2.2| ≤
      ∑ τ : Fin 6 × K × K, |b τ.1 τ.2.1 τ.2.2| := fun τ ↦
    Finset.single_le_sum (f := fun τ : Fin 6 × K × K ↦ |b τ.1 τ.2.1 τ.2.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ τ)
  obtain ⟨M, hMe⟩ : ∃ M, M = ∑ τ : Fin 6 × K × K, |b τ.1 τ.2.1 τ.2.2| := ⟨_, rfl⟩
  rw [← hMe] at hM
  have hM0 : 0 ≤ M := by
    rw [hMe]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hprod : 0 ≤ M * |B| := mul_nonneg hM0 hB0
  have hB1 : B ≤ |B| := le_abs_self B
  refine ⟨⟨hN, hfull, fun τ i ↦ ?_, ⟨(M + 1) * (|B| + 1), fun τ i y hy ↦ ?_⟩, fun x hx ↦ ?_⟩,
    ⟨hw, hoff, fun x hx ↦ ?_⟩, pairEnds_le_one, fun τ ↦ (sum_pairEnds τ).le, hmass, hε, hε1, hη, hr⟩
  · by_cases h : pairEnds τ i = 0
    · have e : pairLeg f b τ i = fun _ ↦ 1 := funext fun y ↦ pairLeg_of_no_end h y
      rw [e]
      exact measurable_const
    · have e : pairLeg f b τ i = fun y ↦ legNum b τ i * f i (legIdx τ i) y :=
        funext fun y ↦ pairLeg_of_end h y
      rw [e]
      exact (hf i _).const_mul _
  · by_cases h : pairEnds τ i = 0
    · rw [pairLeg_of_no_end h, abs_one]
      nlinarith
    · have h1 : |legNum b τ i| ≤ M + 1 := by
        unfold legNum
        split_ifs
        · exact (hM τ).trans (by linarith)
        · rw [abs_one]
          linarith
      rw [pairLeg_of_end h, abs_mul]
      exact mul_le_mul h1 ((hB i _ y hy).trans (by linarith)) (abs_nonneg _) (by linarith)
  · rw [coupling_eq_pairSum]
    exact hE x hx
  · rw [coupling_eq_pairSum]
    exact hnear x hx

variable [∀ i, IsProbabilityMeasure (ν i)]

/-- **(6) `orderTerm_pair`.** The term of the second order of two clusters. -/
theorem orderTerm_pair (HL : NearLegs ν N (pairLeg f b) ε)
    (HZ : ∀ i, NearFun (ν i) (N i) (fun τ ↦ pairLeg f b τ i) (fun τ ↦ pairEnds τ i) 2 (Z i))
    (HR : ∀ i, Response (ν i) (f i) (Z i) (α i) (c i)) (p : Fin 6) :
    orderTerm ν N (pairLeg f b) {pairFst p, pairSnd p} Z 2 =
      curSum (α (pairFst p)) fun j ↦ curSum (α (pairSnd p)) fun l ↦
        2 * pairEntry b c p j l ^ 2 := by
  have h1 := orderTerm_eq_model HL (S := {pairFst p, pairSnd p}) (fun i _ ↦ HZ i)
    (fun i _ ↦ HR i) (Finset.card_pair (pairFst_ne_pairSnd p))
  have h2 : ∀ r : ℝ, (curSum (α (pairFst p)) fun j ↦ curSum (α (pairSnd p)) fun l ↦
      r * pairEntry b c p j l ^ 2) = r * curSum (α (pairFst p)) fun j ↦
        curSum (α (pairSnd p)) fun l ↦ pairEntry b c p j l ^ 2 := fun r ↦
    (curSum_congr fun j ↦ curSum_mul_left _ _ _).trans (curSum_mul_left _ _ _)
  have h3 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by
    rw [Nat.factorial_two]
    norm_num
  rw [h1, sum_model_pair p rfl, h2, h2, h3]
  ring

/-- **(6) `orderTerm_four_sub_pairs`.** THE TERM OF THE FOURTH ORDER LESS THE THREE PRODUCTS OF
    PAIRS IS THE SUM OF THE THREE CYCLES: sixteen times the weighted sum over the currents of the
    four clusters of the three cycles through the numbers of the pairs. -/
theorem orderTerm_four_sub_pairs (HL : NearLegs ν N (pairLeg f b) ε)
    (HZ : ∀ i, NearFun (ν i) (N i) (fun τ ↦ pairLeg f b τ i) (fun τ ↦ pairEnds τ i) 2 (Z i))
    (HR : ∀ i, Response (ν i) (f i) (Z i) (α i) (c i)) :
    orderTerm ν N (pairLeg f b) {0, 1, 2, 3} Z 4 -
        orderTerm ν N (pairLeg f b) {0, 1} Z 2 * orderTerm ν N (pairLeg f b) {2, 3} Z 2 -
        orderTerm ν N (pairLeg f b) {0, 2} Z 2 * orderTerm ν N (pairLeg f b) {1, 3} Z 2 -
        orderTerm ν N (pairLeg f b) {0, 3} Z 2 * orderTerm ν N (pairLeg f b) {1, 2} Z 2 =
      fourSum α fun j₀ j₁ j₂ j₃ ↦ 16 * pairCycles (pairEntry b c) j₀ j₁ j₂ j₃ := by
  have h4 := orderTerm_eq_model HL (S := {0, 1, 2, 3}) (fun i _ ↦ HZ i) (fun i _ ↦ HR i)
    (n := 4) (by decide)
  obtain ⟨G, hG⟩ : ∃ G : Fin 6 → I → I → ℝ, G = pairEntry b c := ⟨_, rfl⟩
  have o : ∀ p : Fin 6, orderTerm ν N (pairLeg f b) {pairFst p, pairSnd p} Z 2 =
      curSum (α (pairFst p)) fun j ↦ curSum (α (pairSnd p)) fun l ↦ 2 * G p j l ^ 2 := fun p ↦ by
    rw [hG]
    exact orderTerm_pair HL HZ HR p
  have o0 : orderTerm ν N (pairLeg f b) {0, 1} Z 2 =
      curSum (α 0) fun j ↦ curSum (α 1) fun l ↦ 2 * G 0 j l ^ 2 := o 0
  have o1 : orderTerm ν N (pairLeg f b) {0, 2} Z 2 =
      curSum (α 0) fun j ↦ curSum (α 2) fun l ↦ 2 * G 1 j l ^ 2 := o 1
  have o2 : orderTerm ν N (pairLeg f b) {0, 3} Z 2 =
      curSum (α 0) fun j ↦ curSum (α 3) fun l ↦ 2 * G 2 j l ^ 2 := o 2
  have o3 : orderTerm ν N (pairLeg f b) {1, 2} Z 2 =
      curSum (α 1) fun j ↦ curSum (α 2) fun l ↦ 2 * G 3 j l ^ 2 := o 3
  have o4 : orderTerm ν N (pairLeg f b) {1, 3} Z 2 =
      curSum (α 1) fun j ↦ curSum (α 3) fun l ↦ 2 * G 4 j l ^ 2 := o 4
  have o5 : orderTerm ν N (pairLeg f b) {2, 3} Z 2 =
      curSum (α 2) fun j ↦ curSum (α 3) fun l ↦ 2 * G 5 j l ^ 2 := o 5
  have q1 := (fourSum_pairs α (fun j l ↦ 2 * G 0 j l ^ 2) fun j l ↦ 2 * G 5 j l ^ 2).1
  have q2 := (fourSum_pairs α (fun j l ↦ 2 * G 1 j l ^ 2) fun j l ↦ 2 * G 4 j l ^ 2).2.1
  have q3 := (fourSum_pairs α (fun j l ↦ 2 * G 2 j l ^ 2) fun j l ↦ 2 * G 3 j l ^ 2).2.2
  have h5 : (fourSum α fun j₀ j₁ j₂ j₃ ↦ 16 * (24 * pairCycles G j₀ j₁ j₂ j₃ +
      6 * pairSquares G j₀ j₁ j₂ j₃)) = 24 * ((fourSum α fun j₀ j₁ j₂ j₃ ↦
        16 * pairCycles G j₀ j₁ j₂ j₃) +
          (fourSum α fun j₀ j₁ j₂ j₃ ↦ 2 * G 0 j₀ j₁ ^ 2 * (2 * G 5 j₂ j₃ ^ 2)) +
          (fourSum α fun j₀ j₁ j₂ j₃ ↦ 2 * G 1 j₀ j₂ ^ 2 * (2 * G 4 j₁ j₃ ^ 2)) +
          fourSum α fun j₀ j₁ j₂ j₃ ↦ 2 * G 2 j₀ j₃ ^ 2 * (2 * G 3 j₁ j₂ ^ 2)) := by
    rw [← fourSum_lin]
    refine fourSum_congr fun j₀ j₁ j₂ j₃ ↦ ?_
    unfold pairSquares
    ring
  have h6 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by
    norm_num [Nat.factorial]
  rw [sum_model_all, ← hG, h5, h6, mul_div_cancel_left₀ _ (by norm_num : (24 : ℝ) ≠ 0)] at h4
  rw [← hG, h4, o0, o1, o2, o3, o4, o5, ← q1, ← q2, ← q3]
  ring

/-- **(6) `sum_cycles_eq`.** The sum over the currents of the four clusters of the three cycles of
    their numbers, in the form with one set of currents for every cluster. -/
theorem sum_cycles_eq (α : Fin 4 → I → ℝ) (β : Fin 4 → Fin 4 → K → K → ℝ)
    (c : Fin 4 → I → K → ℝ) :
    ∑ i ∈ clusterSet I 0, α 0 i.2 * ∑ j ∈ clusterSet I 1, α 1 j.2 *
        ∑ k ∈ clusterSet I 2, α 2 k.2 * ∑ l ∈ clusterSet I 3, α 3 l.2 *
          (16 * threeCycles (currentNum β c) i j k l) =
      fourSum α fun j₀ j₁ j₂ j₃ ↦ 16 * pairCycles (pairEntry (pairNum β) c) j₀ j₁ j₂ j₃ := by
  unfold fourSum
  refine (sum_clusterSet 0 (α 0) _).trans (curSum_congr fun j₀ ↦ ?_)
  refine (sum_clusterSet 1 (α 1) _).trans (curSum_congr fun j₁ ↦ ?_)
  refine (sum_clusterSet 2 (α 2) _).trans (curSum_congr fun j₂ ↦ ?_)
  exact sum_clusterSet 3 (α 3) fun l ↦
    16 * threeCycles (currentNum β c) (0, j₀) (1, j₁) (2, j₂) l

variable {β : Fin 4 → Fin 4 → K → K → ℝ}

/-- **(6) `ClusterLaw.abs_cov_sub_response_le`.** THE COVARIANCE OF TWO FUNCTIONS OF WEAKLY COUPLED
    CLUSTERS IS THE SUM OVER THEIR CURRENTS OF TWICE THE SQUARES OF THE NUMBERS OF THE CURRENTS,
    within `50 (ε³ + 3 η + σ)`. -/
theorem ClusterLaw.abs_cov_sub_response_le
    (H : ClusterLaw ν N (pairLeg f (pairNum β)) pairEnds w c₀ ε η σ)
    (HZ : ∀ i, NearFun (ν i) (N i) (fun τ ↦ pairLeg f (pairNum β) τ i) (fun τ ↦ pairEnds τ i) 2
      (Z i)) (HR : ∀ i, Response (ν i) (f i) (Z i) (α i) (c i)) {m : Finset (Fin 4) → ℝ}
    (hm : ∀ S : Finset (Fin 4), S.Nonempty →
      |m S - ∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν| ≤ σ) (p : Fin 6) :
    |m {pairFst p, pairSnd p} - m {pairFst p} * m {pairSnd p} -
        ∑ i ∈ clusterSet I (pairFst p), α (pairFst p) i.2 * ∑ j ∈ clusterSet I (pairSnd p),
          α (pairSnd p) j.2 * (2 * currentNum β c i j ^ 2)| ≤ 50 * (ε ^ 3 + (3 * η + σ)) := by
  have h1 := H.abs_cov_sub_le HZ hm (pairFst_ne_pairSnd p)
  have h2 : ∑ i ∈ clusterSet I (pairFst p), α (pairFst p) i.2 *
      ∑ j ∈ clusterSet I (pairSnd p), α (pairSnd p) j.2 * (2 * currentNum β c i j ^ 2) =
        curSum (α (pairFst p)) fun j ↦ curSum (α (pairSnd p)) fun l ↦
          2 * pairEntry (pairNum β) c p j l ^ 2 := by
    refine (sum_clusterSet (pairFst p) (α (pairFst p)) _).trans (curSum_congr fun j₀ ↦ ?_)
    exact sum_clusterSet (pairSnd p) (α (pairSnd p)) fun l ↦
      2 * currentNum β c (pairFst p, j₀) l ^ 2
  rwa [h2, ← orderTerm_pair H.legs HZ HR p]

/-- **(6) `ClusterLaw.abs_cumFour_sub_cycles_le`.** THE FOURTH CUMULANT OF FOUR FUNCTIONS OF WEAKLY
    COUPLED CLUSTERS IS THE FOUR OF THEIR CURRENTS: sixteen times the weighted sum over the
    currents of the four clusters of the three cycles through their numbers, within
    `11000 (ε⁵ + 3 η + σ)`. The functions are any functions of integral of the modulus at most one
    that see neither the number one nor single legs; nothing is asked of their derivatives. -/
theorem ClusterLaw.abs_cumFour_sub_cycles_le
    (H : ClusterLaw ν N (pairLeg f (pairNum β)) pairEnds w c₀ ε η σ)
    (HZ : ∀ i, NearFun (ν i) (N i) (fun τ ↦ pairLeg f (pairNum β) τ i) (fun τ ↦ pairEnds τ i) 2
      (Z i)) (HR : ∀ i, Response (ν i) (f i) (Z i) (α i) (c i)) {m : Finset (Fin 4) → ℝ}
    (hm : ∀ S : Finset (Fin 4), S.Nonempty →
      |m S - ∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν| ≤ σ) :
    |rawCumFour m - ∑ i ∈ clusterSet I 0, α 0 i.2 * ∑ j ∈ clusterSet I 1, α 1 j.2 *
        ∑ k ∈ clusterSet I 2, α 2 k.2 * ∑ l ∈ clusterSet I 3, α 3 l.2 *
          (16 * threeCycles (currentNum β c) i j k l)| ≤ 11000 * (ε ^ 5 + (3 * η + σ)) := by
  rw [sum_cycles_eq, ← orderTerm_four_sub_pairs H.legs HZ HR]
  exact H.abs_cumFour_sub_le HZ hm

end Result

end

end Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D
