/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D

/-!
# The moments and the cumulants of a weight with a linear equation of motion, up to errors

Namespace `Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D`.

## What it binds

The mean, the covariance and the third cumulant under a weight `exp (-Φ)` (`potMean`, `potCov`,
`potCum3`, root 2680), the fourth cumulant and the linear fields that keep a law (`potCumFour`,
`LawInvariant`, root 2694), the derivative of a function along a linear field (`linDer`, root
2684), a function of small mean, the indicator of a rare event (`SmallWeight`, root 2717).

## What it holds

1. THE EQUATION OF MOTION (`bddMeas_values`, `potMean_linDer_eq`): along a linear field `B` that
   keeps the law the mean of the force `D_B Φ` times a function `h` is the mean of `D_B h`.
2. PAIRINGS: the ways to take one entry out of a list (`picks`, `length_picks`,
   `length_of_mem_picks`), the sum over the pairings of a list of indices (`wickSum`), the
   product of functions over a list and its derivative (`listProd`, `listProd_cons`,
   `contDiff_listProd`, `linDer_listProd`), sums over lists (`abs_listSum_le`, `listSum_sub`),
   the constant of a product of `m` functions (`wickConst`, `wickConst_nonneg`).
3. THE MOMENT NORMS OF A WEIGHT (`MomentLe`: the `n`-th moment of `h` is at most `S ^ n`):
   `abs_potMean_prod_le`: THE MEAN OF A PRODUCT of at most `n` functions is at most the product
   of their norms, with the constant one (from the inequality of the two means for a list filled
   up with ones: `prod_range_getD`, `sum_range_getD_pow`, `getD_one_nonneg`,
   `list_prod_le_mean_pow`, `abs_listProd_eq`; `bddMeas_listSum`, `bddMeas_listProd`,
   `bddMeas_abs_pow`, `potMean_listSum`, `abs_potMean_prod_le_of_pos`); `momentLe_mono`;
   `abs_potMean_mul_listProd_le`, `abs_potMean_listProd_le`; `momentLe_add`: the norm of a sum
   (`moment_add_le_of_pos`); `momentLe_of_event`: a bound `a` off a rare event of mean `e ^ n`
   and `a + M` on it gives the norm `a + e M`.
4. A WEIGHT WITH A LINEAR EQUATION OF MOTION, UP TO ERRORS (`LinearMotion`): currents `f i` and
   fields `B i` that keep the law; in the `n`-th moment norm the force along `B i` is `f i`
   within `ε`, the derivative of `f j` along `B i` is the number `g i j` within `ε`, the currents
   are at most `T`. `linearMotion_of_event`: from bounds off a rare event.
   `abs_potMean_listProd_sub_wickSum_le`: THE MOMENTS OF THE CURRENTS ARE THE SUMS OVER THE
   PAIRINGS: for `m ≤ n` currents within `wickConst m * (T ^ m * ε)`.
5. THE CUMULANTS OF SQUARES (`near_mul`, `threeCycles`, `wickSum_two`, `wickSum_four`,
   `wickSum_six`, `wickSum_eight`, `mean_of_list`): the covariance of `(f i)²`, `(f j)²` is
   `2 (g i j)²` within `14 T⁴ ε` (`abs_potCov_squares_sub_le`), the third cumulant is
   `8 g i j g j k g i k` within `104 T⁶ ε` (`abs_potCum3_squares_sub_le`), the fourth is `16`
   times the sum of the three cycles through the four indices within `968 T⁸ ε`
   (`abs_potCumFour_squares_sub_le`).
6. THE CUMULANTS ARE LINEAR IN EACH FUNCTION (`bddMeas_finsetSum`, `linear_sum`, `potCov_mul_add`,
   `potCov_symm`, `potCumFour_mul_add`, `potCumFour_rotate_three`, `potCumFour_sums`,
   `potCov_sums`).
7. QUADRATIC OBSERVABLES `Σ α i (f i)²` (`sqObs`, `bddMeas_sqObs`, `momentLe_sqObs`,
   `abs_weighted_sub_le`, `abs_potCov_sqObs_sub_le`, `abs_potCumFour_sqObs_sub_le`) and
   OBSERVABLES THAT ARE A NUMBER PLUS A QUADRATIC ONE WITHIN `ρ` in the fourth moment norm
   (`NearQuad`, `NearQuad.total`, `NearQuad.quad`), with the cumulants of two, three and four
   functions, each near a number in the moment norm (`bddMeas_of_shift`, `abs_potCov_le_moment`,
   `abs_potCum3_le_moment`, `abs_potCumFour_le_moment`: `2 a₁ a₂`, `6 a₁ a₂ a₃`,
   `26 a₁ a₂ a₃ a₄`): `abs_potCov_nearQuad_sub_le`, `abs_potCumFour_nearQuad_sub_le`:
   the covariance is `2 Σ α i α' j (g i j)²`, the fourth cumulant is `16` times the weighted sum
   of the three cycles, with the errors of 5 times the sums of the sizes of the weights, plus
   `2 ((ρ + q)² - q²)` and `26 ((ρ + q)⁴ - q⁴)`, `q` the norm of the quadratic observables.

## From which hypotheses

A compact space with a probability law, a continuous map into a normed space, a smooth potential,
smooth currents, linear fields that keep the law (on a compact group the right moves of its Haar
measure), the bounds of `LinearMotion`; for the covariance `4 ≤ n`, for the third cumulant
`6 ≤ n`, for the fourth `8 ≤ n`. The bounds are bounds of moments: a sum of many currents of
small variance, the flux through a far shell, is small in the norm of 3 where its largest value
is not. The number of currents, the dimension and the box stand in no constant.

## The constants at the values the hypotheses force

`wickConst m` is `0, 1, 2, 5, 10, 25, 56, 157, 400` for `m` from `0` to `8`;
`14 = 10 + 4`, `104 = 56 + 3 · 12 + 2 · 6`, `968 = 400 + 4 · 58 + 3 · 40 + 2 · 6 · 14 + 6 · 8`,
`26 = 1 + 4 + 3 + 12 + 6`. At a level of sharpness `κ` the currents are `√κ` times the curls: `T`
is of the order one, `ε` of the order `κ ^ (-1/2)`, so `T⁸ ε` goes to zero as `κ` grows; from
bounds off a rare event `T` and `ε` carry powers of `log κ`.

## The controls

One current with `g = 1`: the pairings of two, four, six, eight factors are `1`, `3`, `15`, `105`
(the four sums of 5 at ones: `1`, `1 + 2`, `1 + 6 + 8`, `1 + 12 + 12 + 32 + 48`), and the second,
third and fourth cumulants of the square of a standard Gaussian variable are `2`, `8`, `48`.
Independent currents (`g i j = 0` for `i ≠ j`): every main term of 5 at distinct indices is zero.
`ρ → 0`: the errors of 7 are those of 5.

## The row

Root 2717 bounds the cumulants of functions near numbers by their sizes; here their values stand,
up to an error smaller than the sizes. Root 2308 holds the pairings of four at Wilson's weight of
SU(2) with powers of the coupling; here the weight is any weight with the named equation of
motion, so that the weight of every level of a ladder is an instance.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718): a lower
bound of the fourth connected function of the rescaled cube field. At a level of the ladder the
currents are the curls at the plaquettes, `g` is the matrix of the entries of the potentials of
the plaquettes (`plaqEntry`, root 2790), and the fourth cumulant of four cube fields is `16` times
the sum of the three cycles through the four cubes, read from the scalar fields alone.

## The names it supplies

`bddMeas_values`; `potMean_linDer_eq`; `picks`; `length_picks`; `length_of_mem_picks`; `wickSum`;
`listProd`; `listProd_cons`; `contDiff_listProd`; `linDer_listProd`; `abs_listSum_le`;
`listSum_sub`; `wickConst`; `wickConst_nonneg`; `prod_range_getD`; `sum_range_getD_pow`;
`getD_one_nonneg`; `list_prod_le_mean_pow`; `abs_listProd_eq`; `bddMeas_listSum`;
`bddMeas_listProd`; `bddMeas_abs_pow`; `MomentLe`; `potMean_listSum`;
`abs_potMean_prod_le_of_pos`; `momentLe_mono`; `abs_potMean_prod_le`;
`abs_potMean_mul_listProd_le`; `abs_potMean_listProd_le`; `moment_add_le_of_pos`; `momentLe_add`;
`momentLe_of_event`; `LinearMotion`; `linearMotion_of_event`;
`abs_potMean_listProd_sub_wickSum_le`; `near_mul`; `threeCycles`; `wickSum_two`; `wickSum_four`;
`wickSum_six`; `wickSum_eight`; `mean_of_list`; `abs_potCov_squares_sub_le`;
`abs_potCum3_squares_sub_le`; `abs_potCumFour_squares_sub_le`; `bddMeas_finsetSum`; `linear_sum`;
`potCov_mul_add`; `potCov_symm`; `potCumFour_mul_add`; `potCumFour_rotate_three`;
`potCumFour_sums`; `potCov_sums`; `bddMeas_of_shift`; `abs_potCov_le_moment`;
`abs_potCum3_le_moment`; `abs_potCumFour_le_moment`; `sqObs`; `abs_weighted_sub_le`;
`bddMeas_sqObs`; `momentLe_sqObs`; `abs_potCov_sqObs_sub_le`; `abs_potCumFour_sqObs_sub_le`;
`NearQuad`; `NearQuad.total`; `NearQuad.quad`; `abs_potCov_nearQuad_sub_le`;
`abs_potCumFour_nearQuad_sub_le`.

## The domain of the statement

Every compact space with a second countable topology and a Borel probability law, every normed
space, every set of indices, every weight with the bounds of `LinearMotion`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D

open MeasureTheory
open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D

noncomputable section

/-! ## Section 1. The mean on the values of a law and the equation of motion -/

/-- **(1) `bddMeas_values`.** A continuous function on the values of a law is bounded and
    measurable. -/
theorem bddMeas_values {F Ω : Type*} [TopologicalSpace F] [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ι : Ω → F} (hι : Continuous ι) {h : F → ℝ}
    (hh : Continuous h) : BddMeas fun ξ ↦ h (ι ξ) :=
  bddMeas_param (E := ℝ) (Q := fun z : ℝ × F ↦ h z.2) hι (hh.comp continuous_snd) 0

/-- **(1) `potMean_linDer_eq`.** THE EQUATION OF MOTION: along a linear field that keeps the law
    the mean of the force times a function is the mean of the derivative of the function. -/
theorem potMean_linDer_eq {F Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Ω → F} (hι : Continuous ι)
    {B : F →L[ℝ] F} (hB : LawInvariant μ ι B) {Φ h : F → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hh : ContDiff ℝ ∞ h) :
    potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ linDer B Φ (ι ξ) * h (ι ξ)) =
      potMean μ (fun ξ ↦ Φ (ι ξ)) fun ξ ↦ linDer B h (ι ξ) := by
  have hE : ContDiff ℝ ∞ fun u ↦ Real.exp (-Φ u) := hΦ.neg.exp
  have cE : Continuous fun ξ ↦ Real.exp (-Φ (ι ξ)) := hE.continuous.comp hι
  have cΦ : Continuous fun ξ ↦ linDer B Φ (ι ξ) := (contDiff_linDer hΦ B).continuous.comp hι
  have ch : Continuous fun ξ ↦ h (ι ξ) := hh.continuous.comp hι
  have cd : Continuous fun ξ ↦ linDer B h (ι ξ) := (contDiff_linDer hh B).continuous.comp hι
  have i1 : Integrable (fun ξ ↦ Real.exp (-Φ (ι ξ)) * linDer B h (ι ξ)) μ :=
    integrable_comp_compact μ (cE.mul cd)
  have i2 : Integrable (fun ξ ↦ Real.exp (-Φ (ι ξ)) * (linDer B Φ (ι ξ) * h (ι ξ))) μ :=
    integrable_comp_compact μ (cE.mul (cΦ.mul ch))
  have e : ∀ ξ, linDer B (fun u ↦ Real.exp (-Φ u) * h u) (ι ξ) =
      Real.exp (-Φ (ι ξ)) * linDer B h (ι ξ) -
        Real.exp (-Φ (ι ξ)) * (linDer B Φ (ι ξ) * h (ι ξ)) := fun ξ ↦ by
    rw [linDer_mul_fun hE hh, linDer_exp_neg_fun hΦ]
    ring
  have h0 := hB (fun u ↦ Real.exp (-Φ u) * h u) (hE.mul hh)
  simp only [e] at h0
  rw [integral_sub i1 i2] at h0
  unfold potMean
  rw [sub_eq_zero.mp h0]

/-! ## Section 2. Products over a list, the ways to take one entry out, the sum over the
pairings -/

section Lists

variable {I : Type*}

/-- **(2) `picks`.** The ways to take one entry out of a list: the entry and the list without
    it. -/
def picks : List I → List (I × List I)
  | [] => []
  | a :: L => (a, L) :: (picks L).map fun p ↦ (p.1, a :: p.2)

theorem length_picks : ∀ L : List I, (picks L).length = L.length
  | [] => rfl
  | a :: L => by
    rw [picks, List.length_cons, List.length_map, length_picks L, List.length_cons]

theorem length_of_mem_picks :
    ∀ (L : List I) {p : I × List I}, p ∈ picks L → p.2.length + 1 = L.length
  | [], p, h => by simp [picks] at h
  | a :: L, p, h => by
    rw [picks, List.mem_cons] at h
    rcases h with h | h
    · rw [h, List.length_cons]
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp h
      rw [← hqp, List.length_cons, List.length_cons, length_of_mem_picks L hq]

/-- **(2) `wickSum`.** THE SUM OVER THE PAIRINGS of a list of indices, each pairing the product of
    the numbers `g i j` of its pairs, `i` before `j` in the list. The first argument is a bound of
    the length of the list. -/
def wickSum (g : I → I → ℝ) : ℕ → List I → ℝ
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, i :: L => ((picks L).map fun p ↦ g i p.1 * wickSum g n p.2).sum

/-- **(2) `listProd`.** The product of the functions `f i` over a list of indices. -/
def listProd {F : Type*} (f : I → F → ℝ) (L : List I) (u : F) : ℝ :=
  (L.map fun i ↦ f i u).prod

theorem listProd_cons {F : Type*} (f : I → F → ℝ) (a : I) (L : List I) (u : F) :
    listProd f (a :: L) u = f a u * listProd f L u := by
  unfold listProd
  rw [List.map_cons, List.prod_cons]

theorem contDiff_listProd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : I → F → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ∀ L : List I, ContDiff ℝ ∞ (listProd f L)
  | [] => by
    have e : listProd f ([] : List I) = fun _ : F ↦ (1 : ℝ) := rfl
    rw [e]
    exact contDiff_const
  | a :: L => by
    have e : listProd f (a :: L) = fun u ↦ f a u * listProd f L u :=
      funext fun u ↦ listProd_cons f a L u
    rw [e]
    exact (hf a).mul (contDiff_listProd hf L)

/-- **(2) `linDer_listProd`.** The derivative of a product over a list along a linear field. -/
theorem linDer_listProd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : I → F → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (B : F →L[ℝ] F) (u : F) : ∀ L : List I,
      linDer B (listProd f L) u =
        ((picks L).map fun p ↦ linDer B (f p.1) u * listProd f p.2 u).sum
  | [] => by
    have e : listProd f ([] : List I) = fun _ : F ↦ (1 : ℝ) := rfl
    rw [e]
    exact congrArg (fun K : F →L[ℝ] ℝ ↦ K (B u)) (fderiv_const_apply (1 : ℝ))
  | a :: L => by
    have e : listProd f (a :: L) = fun v ↦ f a v * listProd f L v :=
      funext fun v ↦ listProd_cons f a L v
    have h1 : (picks (a :: L)).map (fun p ↦ linDer B (f p.1) u * listProd f p.2 u) =
        (linDer B (f a) u * listProd f L u) ::
          (picks L).map fun p ↦ f a u * (linDer B (f p.1) u * listProd f p.2 u) := by
      rw [picks, List.map_cons, List.map_map]
      refine congrArg _ (List.map_congr_left fun p _ ↦ ?_)
      change linDer B (f p.1) u * listProd f (a :: p.2) u = _
      rw [listProd_cons]
      ring
    rw [e, linDer_mul_fun (hf a) (contDiff_listProd hf L), linDer_listProd hf B u L, h1,
      List.sum_cons, List.sum_map_mul_left]

theorem abs_listSum_le {α : Type*} (h : α → ℝ) {K : ℝ} :
    ∀ l : List α, (∀ p ∈ l, |h p| ≤ K) → |(l.map h).sum| ≤ l.length * K
  | [], _ => by simp
  | a :: l, hK => by
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hK a List.mem_cons_self
    have h2 := abs_listSum_le h l fun p hp ↦ hK p (List.mem_cons_of_mem a hp)
    have h3 := abs_add_le (h a) (l.map h).sum
    have e : ((l.length + 1 : ℕ) : ℝ) * K = K + l.length * K := by
      push_cast
      ring
    rw [e]
    linarith

theorem listSum_sub {α : Type*} (X Y : α → ℝ) :
    ∀ l : List α, (l.map fun p ↦ X p - Y p).sum = (l.map X).sum - (l.map Y).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, listSum_sub X Y l]
    ring

end Lists

/-- **(2) `wickConst`.** The constant of the theorem for a product of `m` functions: `0`, `1`,
    `2`, `5`, `10`, `25`, `56`, `157`, `400` for `m` from `0` to `8`. -/
def wickConst : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => ((m : ℝ) + 2) + ((m : ℝ) + 1) * wickConst m

theorem wickConst_nonneg : ∀ m : ℕ, 0 ≤ wickConst m
  | 0 => le_refl _
  | 1 => zero_le_one
  | m + 2 => by
    have h := wickConst_nonneg m
    have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [wickConst]
    exact add_nonneg (by linarith) (mul_nonneg (by linarith) h)

/-! ## Section 3. The moment norms of a weight -/

section Fill

/-- The product of a list of at most `m` numbers, the places that are left filled with ones. -/
theorem prod_range_getD : ∀ (l : List ℝ) {m : ℕ}, l.length ≤ m →
    ∏ k ∈ Finset.range m, l.getD k 1 = l.prod
  | [], m, _ => by simp
  | x :: l, 0, h => by simp at h
  | x :: l, m + 1, h => by
    have h1 : l.length ≤ m := by
      rw [List.length_cons] at h
      omega
    rw [Finset.prod_range_succ', List.prod_cons, mul_comm x]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [prod_range_getD l h1]

/-- The sum of the powers of such a list. -/
theorem sum_range_getD_pow (n : ℕ) : ∀ (l : List ℝ) {m : ℕ}, l.length ≤ m →
    ∑ k ∈ Finset.range m, l.getD k 1 ^ n =
      (l.map fun x ↦ x ^ n).sum + ((m : ℝ) - l.length)
  | [], m, _ => by simp
  | x :: l, 0, h => by simp at h
  | x :: l, m + 1, h => by
    have h1 : l.length ≤ m := by
      rw [List.length_cons] at h
      omega
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons,
      List.length_cons]
    rw [sum_range_getD_pow n l h1]
    push_cast
    ring

theorem getD_one_nonneg : ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → ∀ k, 0 ≤ l.getD k 1
  | [], _, k => by simp
  | x :: l, h, 0 => by
    rw [List.getD_cons_zero]
    exact h x List.mem_cons_self
  | x :: l, h, k + 1 => by
    rw [List.getD_cons_succ]
    exact getD_one_nonneg (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) k

/-- The inequality of the two means for a list of at most `n` numbers, the places that are left
    filled with ones. -/
theorem list_prod_le_mean_pow {n : ℕ} (hn : 0 < n) {l : List ℝ} (h0 : ∀ x ∈ l, 0 ≤ x)
    (hl : l.length ≤ n) :
    l.prod ≤ ((l.map fun x ↦ x ^ n).sum + ((n : ℝ) - l.length)) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range n) (fun _ ↦ ((n : ℝ))⁻¹)
    (fun k ↦ l.getD k 1 ^ n) (fun _ _ ↦ (inv_pos.mpr hn').le)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne'])
    fun k _ ↦ pow_nonneg (getD_one_nonneg h0 k) n
  have e1 : ∀ k ∈ Finset.range n, (l.getD k 1 ^ n) ^ ((n : ℝ))⁻¹ = l.getD k 1 := fun k _ ↦
    Real.pow_rpow_inv_natCast (getD_one_nonneg h0 k) hn.ne'
  rw [Finset.prod_congr rfl e1, prod_range_getD l hl, ← Finset.mul_sum,
    sum_range_getD_pow n l hl] at h
  rwa [div_eq_inv_mul]

/-- The size of a product over a list as the product of the sizes times the product of the
    quotients. -/
theorem abs_listProd_eq {α : Type*} (x S : α → ℝ) : ∀ l : List α, (∀ a ∈ l, S a ≠ 0) →
    |(l.map x).prod| = (l.map S).prod * (l.map fun a ↦ (S a)⁻¹ * |x a|).prod
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    rw [abs_mul, abs_listProd_eq x S l fun b hb ↦ h b (List.mem_cons_of_mem a hb)]
    have h1 := mul_inv_cancel₀ (h a List.mem_cons_self)
    linear_combination
      (-(|x a| * (l.map S).prod * (l.map fun a ↦ (S a)⁻¹ * |x a|).prod)) * h1

end Fill

section Norms

variable {Ω : Type*} [MeasurableSpace Ω]

theorem bddMeas_listSum {α : Type*} {A : α → Ω → ℝ} : ∀ l : List α, (∀ a ∈ l, BddMeas (A a)) →
    BddMeas fun ξ ↦ (l.map fun a ↦ A a ξ).sum
  | [], _ => bddMeas_const (Ω := Ω) 0
  | a :: l, h => by
    have h1 := bddMeas_add (h a List.mem_cons_self)
      (bddMeas_listSum l fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    simpa only [List.map_cons, List.sum_cons] using h1

theorem bddMeas_listProd {α : Type*} {A : α → Ω → ℝ} : ∀ l : List α, (∀ a ∈ l, BddMeas (A a)) →
    BddMeas fun ξ ↦ (l.map fun a ↦ A a ξ).prod
  | [], _ => bddMeas_const (Ω := Ω) 1
  | a :: l, h => by
    have h1 := bddMeas_mul (h a List.mem_cons_self)
      (bddMeas_listProd l fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    simpa only [List.map_cons, List.prod_cons] using h1

theorem bddMeas_abs_pow {h : Ω → ℝ} (hh : BddMeas h) (n : ℕ) : BddMeas fun ξ ↦ |h ξ| ^ n := by
  obtain ⟨hm, C, hC⟩ := hh
  refine ⟨(continuous_abs.measurable.comp hm).pow_const n, C ^ n, fun ξ ↦ ?_⟩
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg (h ξ)) n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC ξ) n

/-- **(3) `MomentLe`.** THE `n`-TH MOMENT NORM of a bounded function under the weight `exp (-Ψ)`
    is at most `S`. -/
structure MomentLe (μ : Measure Ω) (Ψ : Ω → ℝ) (n : ℕ) (S : ℝ) (h : Ω → ℝ) : Prop where
  /-- the function is bounded and measurable -/
  meas : BddMeas h
  /-- the bound is not negative -/
  nonneg : 0 ≤ S
  /-- the moment -/
  moment : potMean μ Ψ (fun ξ ↦ |h ξ| ^ n) ≤ S ^ n

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {Ψ : Ω → ℝ}

theorem potMean_listSum {α : Type*} (hΨ : BddMeas Ψ) {A : α → Ω → ℝ} :
    ∀ l : List α, (∀ a ∈ l, BddMeas (A a)) →
      potMean μ Ψ (fun ξ ↦ (l.map fun a ↦ A a ξ).sum) =
        (l.map fun a ↦ potMean μ Ψ (A a)).sum
  | [], _ => by
    simp only [List.map_nil, List.sum_nil]
    exact potMean_const μ hΨ 0
  | a :: l, h => by
    have h1 : ∀ b ∈ l, BddMeas (A b) := fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]
    rw [potMean_add μ hΨ (h a List.mem_cons_self) (bddMeas_listSum l h1),
      potMean_listSum hΨ l h1]

/-- The mean of a product of at most `n` functions with positive sizes. -/
theorem abs_potMean_prod_le_of_pos {α : Type*} (hΨ : BddMeas Ψ) {n : ℕ} (hn : 0 < n)
    {A : α → Ω → ℝ} {S : α → ℝ} (l : List α) (h : ∀ a ∈ l, MomentLe μ Ψ n (S a) (A a))
    (hS : ∀ a ∈ l, 0 < S a) (hl : l.length ≤ n) :
    |potMean μ Ψ fun ξ ↦ (l.map fun a ↦ A a ξ).prod| ≤ (l.map S).prod := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (l.map S).prod := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    refine List.prod_pos fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hS a ha
  have cT : ∀ a ∈ l, BddMeas fun ξ ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n := fun a ha ↦
    bddMeas_const_mul _ (bddMeas_abs_pow (h a ha).meas n)
  have cG := bddMeas_listSum (A := fun a ξ ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n) l cT
  -- the product is at most the mean of the powers
  have key : ∀ ξ, |(l.map fun a ↦ A a ξ).prod| ≤
      P / n * ((n : ℝ) - l.length) + P / n * (l.map fun a ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n).sum := by
    intro ξ
    have h1 := list_prod_le_mean_pow hn (l := l.map fun a ↦ (S a)⁻¹ * |A a ξ|)
      (fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact mul_nonneg (inv_pos.mpr (hS a ha)).le (abs_nonneg _))
      (by rwa [List.length_map])
    have e1 : ((l.map fun a ↦ (S a)⁻¹ * |A a ξ|).map fun x ↦ x ^ n) =
        l.map fun a ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n := by
      rw [List.map_map]
      refine List.map_congr_left fun a _ ↦ ?_
      change ((S a)⁻¹ * |A a ξ|) ^ n = _
      rw [mul_pow, inv_pow]
    rw [e1, List.length_map] at h1
    rw [abs_listProd_eq (fun a ↦ A a ξ) S l fun a ha ↦ (hS a ha).ne', ← hP]
    refine (mul_le_mul_of_nonneg_left h1 hP0.le).trans (le_of_eq ?_)
    ring
  -- the mean of the powers
  have hG : potMean μ Ψ (fun ξ ↦ (l.map fun a ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n).sum) ≤
      l.length := by
    rw [potMean_listSum μ hΨ (A := fun a ξ ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n) l cT]
    have h2 := abs_listSum_le
      (fun a ↦ potMean μ Ψ fun ξ ↦ (S a ^ n)⁻¹ * |A a ξ| ^ n) (K := 1) l fun a ha ↦ by
        have hSa : 0 < S a ^ n := pow_pos (hS a ha) n
        have h3 := potMean_nonneg μ Ψ (A := fun ξ ↦ |A a ξ| ^ n) fun ξ ↦
          pow_nonneg (abs_nonneg _) n
        rw [potMean_const_mul, abs_of_nonneg (mul_nonneg (inv_pos.mpr hSa).le h3),
          inv_mul_le_iff₀ hSa, mul_one]
        exact (h a ha).moment
    rw [mul_one] at h2
    exact (le_abs_self _).trans h2
  refine (abs_potMean_le_of_abs_le_add μ hΨ (bddMeas_listProd l fun a ha ↦ (h a ha).meas) cG
    key).trans ?_
  rw [← hP]
  have hPn : 0 ≤ P / n := (div_pos hP0 hn').le
  have h4 := mul_le_mul_of_nonneg_left hG hPn
  have e2 : P / n * (l.length : ℝ) + P / n * ((n : ℝ) - l.length) = P := by
    rw [← mul_add, add_sub_cancel, div_mul_cancel₀ _ hn'.ne']
  linarith

omit [IsProbabilityMeasure μ] in
/-- The size of a function may be enlarged. -/
theorem momentLe_mono {n : ℕ} {S S' : ℝ} {h : Ω → ℝ} (H : MomentLe μ Ψ n S h) (hS : S ≤ S') :
    MomentLe μ Ψ n S' h :=
  ⟨H.meas, H.nonneg.trans hS, H.moment.trans (pow_le_pow_left₀ H.nonneg hS n)⟩

/-- **(3) `abs_potMean_prod_le`.** THE MEAN OF A PRODUCT of at most `n` functions is at most the
    product of their `n`-th moment norms. -/
theorem abs_potMean_prod_le {α : Type*} (hΨ : BddMeas Ψ) {n : ℕ} (hn : 0 < n) {A : α → Ω → ℝ}
    {S : α → ℝ} (l : List α) (h : ∀ a ∈ l, MomentLe μ Ψ n (S a) (A a)) (hl : l.length ≤ n) :
    |potMean μ Ψ fun ξ ↦ (l.map fun a ↦ A a ξ).prod| ≤ (l.map S).prod := by
  have hc : Continuous fun η : ℝ ↦ (l.map fun a ↦ S a + η).prod :=
    continuous_list_prod l fun a _ ↦ continuous_const.add continuous_id
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  have hη' : 0 < η := hη
  exact abs_potMean_prod_le_of_pos μ hΨ hn l
    (fun a ha ↦ momentLe_mono μ (h a ha) (le_add_of_nonneg_right hη'.le))
    (fun a ha ↦ add_pos_of_nonneg_of_pos (h a ha).nonneg hη') hl

/-- One function times the product of the functions over a list. -/
theorem abs_potMean_mul_listProd_le {I : Type*} (hΨ : BddMeas Ψ) {n : ℕ} {R : Ω → ℝ}
    {F : I → Ω → ℝ} {ε T : ℝ} (hR : MomentLe μ Ψ n ε R) (hF : ∀ i, MomentLe μ Ψ n T (F i))
    (L : List I) (hL : 1 + L.length ≤ n) :
    |potMean μ Ψ fun ξ ↦ R ξ * (L.map fun i ↦ F i ξ).prod| ≤ ε * T ^ L.length := by
  have h := abs_potMean_prod_le μ hΨ (n := n) (by omega)
    (A := fun a : Option I ↦ a.elim R F) (S := fun a : Option I ↦ a.elim ε fun _ ↦ T)
    (none :: L.map some) (fun a _ ↦ by
      cases a with
      | none => exact hR
      | some i => exact hF i)
    (by rw [List.length_cons, List.length_map]; omega)
  have e1 : ∀ ξ, ((none :: L.map some).map fun a : Option I ↦ a.elim R F ξ).prod =
      R ξ * (L.map fun i ↦ F i ξ).prod := fun ξ ↦ by
    rw [List.map_cons, List.prod_cons, List.map_map]
    rfl
  have e2 : ((none :: L.map some).map fun a : Option I ↦ a.elim ε fun _ ↦ T).prod =
      ε * T ^ L.length := by
    rw [List.map_cons, List.prod_cons, List.map_map]
    have e3 : (L.map ((fun a : Option I ↦ a.elim ε fun _ ↦ T) ∘ some)) = L.map fun _ ↦ T := rfl
    rw [e3, List.map_const', List.prod_replicate]
    rfl
  simp only [e1] at h
  rwa [e2] at h

/-- The product of the functions over a list. -/
theorem abs_potMean_listProd_le {I : Type*} (hΨ : BddMeas Ψ) {n : ℕ} {F : I → Ω → ℝ} {T : ℝ}
    (hF : ∀ i, MomentLe μ Ψ n T (F i)) (L : List I) (hL : L.length ≤ n) :
    |potMean μ Ψ fun ξ ↦ (L.map fun i ↦ F i ξ).prod| ≤ T ^ L.length := by
  rcases Nat.eq_zero_or_pos L.length with h0 | h0
  · obtain rfl : L = [] := List.length_eq_zero_iff.mp h0
    have e1 : (fun ξ : Ω ↦ (([] : List I).map fun i ↦ F i ξ).prod) = fun _ ↦ (1 : ℝ) := rfl
    rw [e1, potMean_const μ hΨ, abs_one, List.length_nil, pow_zero]
  · have h := abs_potMean_prod_le μ hΨ (h0.trans_le hL) (A := F) (S := fun _ ↦ T) L
      (fun i _ ↦ hF i) hL
    rwa [List.map_const', List.prod_replicate] at h

/-- The moment of a sum of two functions with positive sizes. -/
theorem moment_add_le_of_pos (hΨ : BddMeas Ψ) {n : ℕ} {S S' : ℝ} {h h' : Ω → ℝ}
    (H : MomentLe μ Ψ n S h) (H' : MomentLe μ Ψ n S' h') (hS : 0 < S) (hS' : 0 < S') :
    potMean μ Ψ (fun ξ ↦ |h ξ + h' ξ| ^ n) ≤ (S + S') ^ n := by
  have hsum : 0 < S + S' := add_pos hS hS'
  have hSn : 0 < S ^ n := pow_pos hS n
  have hSn' : 0 < S' ^ n := pow_pos hS' n
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = S / (S + S') := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = S' / (S + S') := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact (div_pos hS hsum).le
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact (div_pos hS' hsum).le
  have hpq : p + q = 1 := by rw [hp, hq, ← add_div, div_self hsum.ne']
  have e1 : (S + S') * p = S := by rw [hp, mul_div_cancel₀ _ hsum.ne']
  have e2 : (S + S') * q = S' := by rw [hq, mul_div_cancel₀ _ hsum.ne']
  have cT := bddMeas_add
    (bddMeas_const_mul ((S + S') ^ n * (p * (S ^ n)⁻¹)) (bddMeas_abs_pow H.meas n))
    (bddMeas_const_mul ((S + S') ^ n * (q * (S' ^ n)⁻¹)) (bddMeas_abs_pow H'.meas n))
  -- the power of a mean is at most the mean of the powers
  have k0 : ∀ ξ, |(|h ξ + h' ξ| ^ n)| ≤ 0 + 1 * ((S + S') ^ n * (p * (S ^ n)⁻¹) * |h ξ| ^ n +
      (S + S') ^ n * (q * (S' ^ n)⁻¹) * |h' ξ| ^ n) := by
    intro ξ
    rw [zero_add, one_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]
    have u0 : 0 ≤ S⁻¹ * |h ξ| := mul_nonneg (inv_pos.mpr hS).le (abs_nonneg _)
    have v0 : 0 ≤ S'⁻¹ * |h' ξ| := mul_nonneg (inv_pos.mpr hS').le (abs_nonneg _)
    have k1 := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.mpr u0) (Set.mem_Ici.mpr v0) hp0 hq0 hpq
    simp only [smul_eq_mul] at k1
    have k2 : |h ξ + h' ξ| ≤ (S + S') * (p * (S⁻¹ * |h ξ|) + q * (S'⁻¹ * |h' ξ|)) := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      have k3 : (S + S') * (p * (S⁻¹ * |h ξ|) + q * (S'⁻¹ * |h' ξ|)) =
          (S + S') * p * S⁻¹ * |h ξ| + (S + S') * q * S'⁻¹ * |h' ξ| := by ring
      rw [k3, e1, e2, mul_inv_cancel₀ hS.ne', mul_inv_cancel₀ hS'.ne', one_mul, one_mul]
    refine (pow_le_pow_left₀ (abs_nonneg _) k2 n).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left k1 (pow_pos hsum n).le).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, inv_pow, inv_pow]
    ring
  have key := abs_potMean_le_of_abs_le_add μ hΨ (bddMeas_abs_pow (bddMeas_add H.meas H'.meas) n)
    cT (p := 0) (c := 1) k0
  rw [zero_add, one_mul] at key
  refine (le_abs_self _).trans (key.trans ?_)
  have cT1 := bddMeas_const_mul ((S + S') ^ n * (q * (S' ^ n)⁻¹)) (bddMeas_abs_pow H'.meas n)
  rw [potMean_mul_add μ hΨ (bddMeas_abs_pow H.meas n) cT1, potMean_const_mul]
  have hSS : 0 ≤ (S + S') ^ n := (pow_pos hsum n).le
  have k1 := mul_le_mul_of_nonneg_left H.moment
    (mul_nonneg hSS (mul_nonneg hp0 (inv_pos.mpr hSn).le))
  have k2 := mul_le_mul_of_nonneg_left H'.moment
    (mul_nonneg hSS (mul_nonneg hq0 (inv_pos.mpr hSn').le))
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  have k3 : (S + S') ^ n * (p * (S ^ n)⁻¹) * S ^ n +
      (S + S') ^ n * (q * (S' ^ n)⁻¹) * S' ^ n =
      (S + S') ^ n * (p * ((S ^ n)⁻¹ * S ^ n) + q * ((S' ^ n)⁻¹ * S' ^ n)) := by ring
  rw [k3, inv_mul_cancel₀ hSn.ne', inv_mul_cancel₀ hSn'.ne', mul_one, mul_one, hpq, mul_one]

/-- **(3) `momentLe_add`.** The moment norm of a sum. -/
theorem momentLe_add (hΨ : BddMeas Ψ) {n : ℕ} {S S' : ℝ} {h h' : Ω → ℝ}
    (H : MomentLe μ Ψ n S h) (H' : MomentLe μ Ψ n S' h') :
    MomentLe μ Ψ n (S + S') fun ξ ↦ h ξ + h' ξ := by
  refine ⟨bddMeas_add H.meas H'.meas, add_nonneg H.nonneg H'.nonneg, ?_⟩
  have hc : Continuous fun η : ℝ ↦ (S + η + (S' + η)) ^ n := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  have hη' : 0 < η := hη
  exact moment_add_le_of_pos μ hΨ (momentLe_mono μ H (le_add_of_nonneg_right hη'.le))
    (momentLe_mono μ H' (le_add_of_nonneg_right hη'.le))
    (add_pos_of_nonneg_of_pos H.nonneg hη') (add_pos_of_nonneg_of_pos H'.nonneg hη')

/-- **(3) `momentLe_of_event`.** A function that is at most `a` up to `M` times a function of mean
    at most `e ^ n`, the indicator of a rare event: its moment norm is at most `a + e M`. -/
theorem momentLe_of_event (hΨ : BddMeas Ψ) {b : Ω → ℝ} {e : ℝ} {n : ℕ}
    (hb : SmallWeight μ Ψ b e n) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) {h : Ω → ℝ}
    (hh : BddMeas h) (h1 : ∀ ξ, |h ξ| ≤ a + M * b ξ) : MomentLe μ Ψ n (a + e * M) h := by
  have k1 : NearLe b e 1 a (a + e * M) fun ξ ↦ |h ξ| := by
    have k2 : NearTo b M a 0 fun ξ ↦ |h ξ| := fun ξ ↦ by
      rw [sub_zero, abs_abs]
      exact h1 ξ
    have k3 := nearLe_of_nearTo hb.pos hM ha k2
    simpa only [sub_zero] using k3
  have k4 : ∀ m : ℕ, NearLe b e m (a ^ m) ((a + e * M) ^ m) fun ξ ↦ |h ξ| ^ m := by
    intro m
    induction m with
    | zero => exact ⟨by simp, by simp, fun ξ ↦ by simp⟩
    | succ m ih =>
      have k5 := nearLe_mul hb.nonneg hb.le_one hb.pos hb.small ih k1
      simpa only [pow_succ] using k5
  exact ⟨hh, add_nonneg ha (mul_nonneg hb.pos.le hM), (le_abs_self _).trans
    (abs_potMean_le_of_nearLe μ hΨ (bddMeas_abs_pow hh n) hb (k4 n))⟩

end Norms

/-! ## Section 4. The moments of a weight with a linear equation of motion -/

/-- **(4) `LinearMotion`.** A WEIGHT WITH A LINEAR EQUATION OF MOTION, UP TO ERRORS. The weight is
    `exp (-Φ)` on the values `ι ξ` of a law. Every index `i` has a function `f i`, a current, and a
    linear field `B i` that keeps the law. In the `n`-th moment norm of the weight: the currents
    are at most `T`; the force along `B i` is the current `f i` within `ε`; the derivative of `f j`
    along `B i` is the number `g i j` within `ε`. -/
structure LinearMotion {F Ω I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ω] (μ : Measure Ω) (ι : Ω → F) (Φ : F → ℝ) (f : I → F → ℝ)
    (B : I → F →L[ℝ] F) (g : I → I → ℝ) (n : ℕ) (T ε : ℝ) : Prop where
  /-- the potential is smooth -/
  pot : ContDiff ℝ ∞ Φ
  /-- the currents are smooth -/
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  /-- the linear fields keep the law -/
  law : ∀ i, LawInvariant μ ι (B i)
  /-- the size of the currents is at least one -/
  one_le : 1 ≤ T
  /-- the size of the currents -/
  size : ∀ i, MomentLe μ (fun ξ ↦ Φ (ι ξ)) n T fun ξ ↦ f i (ι ξ)
  /-- the equation of motion -/
  motion : ∀ i, MomentLe μ (fun ξ ↦ Φ (ι ξ)) n ε fun ξ ↦ linDer (B i) Φ (ι ξ) - f i (ι ξ)
  /-- the derivatives of the currents -/
  flow : ∀ i j, MomentLe μ (fun ξ ↦ Φ (ι ξ)) n ε fun ξ ↦ linDer (B i) (f j) (ι ξ) - g i j
  /-- the size of the numbers -/
  entry : ∀ i j, |g i j| ≤ T ^ 2

section Moments

variable {F Ω I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F} {Φ : F → ℝ} {f : I → F → ℝ}
  {B : I → F →L[ℝ] F} {g : I → I → ℝ} {n : ℕ} {T ε : ℝ}

omit [SecondCountableTopology Ω] in
/-- **(4) `linearMotion_of_event`.** The bounds of the equation of motion off a rare event, a
    function `b` of mean at most `e ^ n`, give them in the `n`-th moment norm. -/
theorem linearMotion_of_event (hι : Continuous ι) (hΦ : ContDiff ℝ ∞ Φ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hB : ∀ i, LawInvariant μ ι (B i)) {b : Ω → ℝ} {e M : ℝ}
    (hb : SmallWeight μ (fun ξ ↦ Φ (ι ξ)) b e n) (hT : 1 ≤ T) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (h1 : ∀ i ξ, |f i (ι ξ)| ≤ T + M * b ξ)
    (h2 : ∀ i ξ, |linDer (B i) Φ (ι ξ) - f i (ι ξ)| ≤ ε + M * b ξ)
    (h3 : ∀ i j ξ, |linDer (B i) (f j) (ι ξ) - g i j| ≤ ε + M * b ξ)
    (h4 : ∀ i j, |g i j| ≤ T ^ 2) :
    LinearMotion μ ι Φ f B g n (T + e * M) (ε + e * M) := by
  have hΨ : BddMeas fun ξ ↦ Φ (ι ξ) := bddMeas_values hι hΦ.continuous
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have heM : 0 ≤ e * M := mul_nonneg hb.pos.le hM
  exact
    { pot := hΦ
      smooth := hf
      law := hB
      one_le := by linarith
      size := fun i ↦ momentLe_of_event μ hΨ hb hT0 hM (bddMeas_values hι (hf i).continuous) (h1 i)
      motion := fun i ↦ momentLe_of_event μ hΨ hb hε hM
        (bddMeas_values (h := fun u ↦ linDer (B i) Φ u - f i u) hι
          ((contDiff_linDer hΦ (B i)).continuous.sub (hf i).continuous)) (h2 i)
      flow := fun i j ↦ momentLe_of_event μ hΨ hb hε hM
        (bddMeas_values (h := fun u ↦ linDer (B i) (f j) u - g i j) hι
          ((contDiff_linDer (hf j) (B i)).continuous.sub continuous_const)) (h3 i j)
      entry := fun i j ↦ (h4 i j).trans (pow_le_pow_left₀ hT0 (by linarith) 2) }

/-- **(4) `abs_potMean_listProd_sub_wickSum_le`.** THE MOMENTS OF THE CURRENTS ARE THE SUMS OVER
    THE PAIRINGS: for every list of `m ≤ n` indices the mean of the product of its currents under
    the weight is the sum over the pairings of the list within `wickConst m * (T ^ m * ε)`. -/
theorem abs_potMean_listProd_sub_wickSum_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) :
    ∀ (k : ℕ) (L : List I), L.length ≤ k → L.length ≤ n →
      |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ listProd f L (ι ξ)) - wickSum g k L| ≤
        wickConst L.length * (T ^ L.length * ε) := by
  have hΨ : BddMeas fun ξ ↦ Φ (ι ξ) := bddMeas_values hι H.pot.continuous
  have hT0 : 0 ≤ T := zero_le_one.trans H.one_le
  have hcd : ∀ L : List I, BddMeas fun ξ ↦ listProd f L (ι ξ) := fun L ↦
    bddMeas_values hι (contDiff_listProd H.smooth L).continuous
  have hnil : ∀ k, |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ listProd f ([] : List I) (ι ξ)) -
      wickSum g k ([] : List I)| ≤
        wickConst ([] : List I).length * (T ^ ([] : List I).length * ε) := by
    intro k
    have h1 : (fun ξ ↦ listProd f ([] : List I) (ι ξ)) = fun _ : Ω ↦ (1 : ℝ) := rfl
    have h2 : wickSum g k ([] : List I) = 1 := by cases k <;> rfl
    have h3 : wickConst ([] : List I).length = 0 := rfl
    rw [h1, h2, h3, potMean_const μ hΨ, sub_self, abs_zero, zero_mul]
  intro k
  induction k with
  | zero =>
    intro L hk _
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hk)
    exact hnil 0
  | succ k ih =>
    intro L hk hn
    rcases L with _ | ⟨i, L⟩
    · exact hnil (k + 1)
    have hε : 0 ≤ ε := (H.motion i).nonneg
    have hk' : L.length ≤ k := by
      rw [List.length_cons] at hk
      omega
    have hn' : 1 + L.length ≤ n := by
      rw [List.length_cons] at hn
      omega
    -- the error of the force
    have hR : |potMean μ (fun ξ ↦ Φ (ι ξ)) fun ξ ↦
        (linDer (B i) Φ (ι ξ) - f i (ι ξ)) * listProd f L (ι ξ)| ≤ ε * T ^ L.length :=
      abs_potMean_mul_listProd_le μ hΨ (H.motion i) H.size L hn'
    -- the mean of the derivative along the move, one current after the other
    have hD : potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ linDer (B i) Φ (ι ξ) * listProd f L (ι ξ)) =
        ((picks L).map fun p ↦ potMean μ (fun ξ ↦ Φ (ι ξ)) fun ξ ↦
          linDer (B i) (f p.1) (ι ξ) * listProd f p.2 (ι ξ)).sum := by
      rw [potMean_linDer_eq hι (H.law i) H.pot (contDiff_listProd H.smooth L)]
      simp only [linDer_listProd H.smooth (B i)]
      exact potMean_listSum μ hΨ
        (A := fun (p : I × List I) ξ ↦ linDer (B i) (f p.1) (ι ξ) * listProd f p.2 (ι ξ))
        (picks L) fun p _ ↦ bddMeas_mul (bddMeas_values hι
          (contDiff_linDer (H.smooth p.1) (B i)).continuous) (hcd p.2)
    have hfirst : potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ listProd f (i :: L) (ι ξ)) =
        potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ linDer (B i) Φ (ι ξ) * listProd f L (ι ξ)) -
          potMean μ (fun ξ ↦ Φ (ι ξ))
            (fun ξ ↦ (linDer (B i) Φ (ι ξ) - f i (ι ξ)) * listProd f L (ι ξ)) := by
      have h1 := potMean_add μ hΨ (hcd (i :: L)) (bddMeas_mul (H.motion i).meas (hcd L))
      have h2 : (fun ξ ↦ listProd f (i :: L) (ι ξ) +
          (linDer (B i) Φ (ι ξ) - f i (ι ξ)) * listProd f L (ι ξ)) =
          fun ξ ↦ linDer (B i) Φ (ι ξ) * listProd f L (ι ξ) := funext fun ξ ↦ by
        rw [listProd_cons]
        ring
      rw [h2] at h1
      rw [h1, add_sub_cancel_right]
    -- one term
    have hterm : ∀ p ∈ picks L, |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦
        linDer (B i) (f p.1) (ι ξ) * listProd f p.2 (ι ξ)) - g i p.1 * wickSum g k p.2| ≤
          T ^ 2 * (wickConst p.2.length * (T ^ p.2.length * ε)) + ε * T ^ p.2.length := by
      intro p hp
      have hlen := length_of_mem_picks L hp
      have h1 := ih p.2 (by omega) (by omega)
      have hQ : |potMean μ (fun ξ ↦ Φ (ι ξ)) fun ξ ↦
          (linDer (B i) (f p.1) (ι ξ) - g i p.1) * listProd f p.2 (ι ξ)| ≤
            ε * T ^ p.2.length :=
        abs_potMean_mul_listProd_le μ hΨ (H.flow i p.1) H.size p.2 (by omega)
      have h2 : potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦
          linDer (B i) (f p.1) (ι ξ) * listProd f p.2 (ι ξ)) =
          g i p.1 * potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ listProd f p.2 (ι ξ)) +
            potMean μ (fun ξ ↦ Φ (ι ξ))
              (fun ξ ↦ (linDer (B i) (f p.1) (ι ξ) - g i p.1) * listProd f p.2 (ι ξ)) := by
        rw [← potMean_mul_add μ hΨ (hcd p.2) (bddMeas_mul (H.flow i p.1).meas (hcd p.2))]
        refine congrArg _ (funext fun ξ ↦ ?_)
        ring
      have h3 : ∀ x w r : ℝ, g i p.1 * x + r - g i p.1 * w = g i p.1 * (x - w) + r :=
        fun x w r ↦ by ring
      rw [h2, h3]
      refine (abs_add_le _ _).trans (add_le_add ?_ hQ)
      rw [abs_mul]
      exact mul_le_mul (H.entry i p.1) h1 (abs_nonneg _) (sq_nonneg T)
    -- the sum of the terms
    have hfin : ∀ X R W D : ℝ, |X - W| ≤ D → |R| ≤ ε * T ^ L.length →
        |X - R - W| ≤ D + ε * T ^ L.length := by
      intro X R W D h1 h2
      have e1 : X - R - W = X - W - R := by ring
      rw [e1]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hw : wickSum g (k + 1) (i :: L) =
        ((picks L).map fun p ↦ g i p.1 * wickSum g k p.2).sum := rfl
    rw [hfirst, hD, hw]
    rcases L with _ | ⟨a, L⟩
    · refine (hfin _ _ _ 0 (by simp [picks]) hR).trans ?_
      have h1 : wickConst ([i] : List I).length = 1 := rfl
      rw [h1, List.length_nil, List.length_singleton, pow_zero, pow_one, mul_one, zero_add,
        one_mul]
      exact le_mul_of_one_le_left hε H.one_le
    have hterm' : ∀ p ∈ picks (a :: L), |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦
        linDer (B i) (f p.1) (ι ξ) * listProd f p.2 (ι ξ)) - g i p.1 * wickSum g k p.2| ≤
          T ^ 2 * (wickConst L.length * (T ^ L.length * ε)) + ε * T ^ L.length := by
      intro p hp
      have hl : p.2.length = L.length := by
        have h1 := length_of_mem_picks (a :: L) hp
        rw [List.length_cons] at h1
        omega
      have h := hterm p hp
      rwa [hl] at h
    have hs := abs_listSum_le (fun p : I × List I ↦ potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦
      linDer (B i) (f p.1) (ι ξ) * listProd f p.2 (ι ξ)) - g i p.1 * wickSum g k p.2)
      (picks (a :: L)) hterm'
    rw [length_picks, listSum_sub, List.length_cons] at hs
    refine (hfin _ _ _ _ hs hR).trans ?_
    have hw2 : wickConst (i :: a :: L).length =
        ((L.length : ℝ) + 2) + ((L.length : ℝ) + 1) * wickConst L.length := rfl
    rw [hw2]
    simp only [List.length_cons]
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = wickConst L.length := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = T ^ L.length := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact pow_nonneg hT0 _
    rw [← hC, pow_succ T (L.length + 1), pow_succ T L.length, ← hx]
    push_cast
    have hm : (0 : ℝ) ≤ (L.length : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ (L.length : ℝ) := Nat.cast_nonneg _
      linarith
    have hT2 : T ≤ T * T := le_mul_of_one_le_left hT0 H.one_le
    have hdx : 0 ≤ ε * x := mul_nonneg hε hx0
    have k1 : ε * x ≤ ε * x * (T * T) := le_mul_of_one_le_right hdx (H.one_le.trans hT2)
    have k2 : ε * x * T ≤ ε * x * (T * T) := mul_le_mul_of_nonneg_left hT2 hdx
    have k3 := mul_le_mul_of_nonneg_left k1 hm
    linarith [k2, k3]

end Moments

/-! ## Section 5. The cumulants of the squares of the currents -/

/-- A product of two numbers near two numbers. -/
theorem near_mul {x x' y y' a c X Y : ℝ} (h1 : |x - x'| ≤ a) (h2 : |y - y'| ≤ c) (hX : |x| ≤ X)
    (hY : |y'| ≤ Y) : |x * y - x' * y'| ≤ X * c + a * Y := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hX h2 (abs_nonneg _) ((abs_nonneg _).trans hX)
  · rw [abs_mul]
    exact mul_le_mul h1 hY (abs_nonneg _) ((abs_nonneg _).trans h1)

section Pairings

variable {I : Type*} (g : I → I → ℝ)

/-- **(5) `threeCycles`.** The three cycles through four indices. -/
def threeCycles (i j k l : I) : ℝ :=
  g i j * g j k * g k l * g i l + g i j * g j l * g k l * g i k + g i k * g j k * g j l * g i l

theorem wickSum_two (i : I) : wickSum g 2 [i, i] = g i i := by
  simp only [wickSum, picks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    add_zero]

/-- The three pairings of two squares. -/
theorem wickSum_four (i j : I) :
    wickSum g 4 [i, i, j, j] = g i i * g j j + 2 * g i j ^ 2 := by
  simp only [wickSum, picks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    add_zero]
  ring

/-- The fifteen pairings of three squares. -/
theorem wickSum_six (i j k : I) : wickSum g 6 [i, i, j, j, k, k] =
    g i i * g j j * g k k + 2 * (g i i * g j k ^ 2 + g j j * g i k ^ 2 + g k k * g i j ^ 2) +
      8 * (g i j * g j k * g i k) := by
  simp only [wickSum, picks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    add_zero]
  ring

/-- The hundred and five pairings of four squares. -/
theorem wickSum_eight (i j k l : I) : wickSum g 8 [i, i, j, j, k, k, l, l] =
    g i i * g j j * g k k * g l l +
      2 * (g i i * g j j * g k l ^ 2 + g i i * g k k * g j l ^ 2 + g i i * g l l * g j k ^ 2 +
        g j j * g k k * g i l ^ 2 + g j j * g l l * g i k ^ 2 + g k k * g l l * g i j ^ 2) +
      4 * (g i j ^ 2 * g k l ^ 2 + g i k ^ 2 * g j l ^ 2 + g i l ^ 2 * g j k ^ 2) +
      8 * (g i i * (g j k * g k l * g j l) + g j j * (g i k * g k l * g i l) +
        g k k * (g i j * g j l * g i l) + g l l * (g i j * g j k * g i k)) +
      16 * threeCycles g i j k l := by
  simp only [wickSum, picks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    add_zero, threeCycles]
  ring

end Pairings

section Squares

variable {F Ω I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F} {Φ : F → ℝ} {f : I → F → ℝ}
  {B : I → F →L[ℝ] F} {g : I → I → ℝ} {n : ℕ} {T ε : ℝ}

/-- **(5) `mean_of_list`.** The mean of a function that is the product over a list: near the sum
    over the pairings, and its size. -/
theorem mean_of_list (hι : Continuous ι) (H : LinearMotion μ ι Φ f B g n T ε)
    (L : List I) (hL : L.length ≤ n) {A : Ω → ℝ} (hA : ∀ ξ, A ξ = listProd f L (ι ξ)) {W c : ℝ}
    (hW : wickSum g L.length L = W) (hc : wickConst L.length = c) :
    |potMean μ (fun ξ ↦ Φ (ι ξ)) A - W| ≤ c * (T ^ L.length * ε) ∧
      |potMean μ (fun ξ ↦ Φ (ι ξ)) A| ≤ T ^ L.length := by
  rw [funext hA, ← hW, ← hc]
  exact ⟨abs_potMean_listProd_sub_wickSum_le hι H L.length L le_rfl hL,
    abs_potMean_listProd_le μ (bddMeas_values hι H.pot.continuous) H.size L hL⟩

/-- **(5) `abs_potCov_squares_sub_le`.** THE COVARIANCE OF TWO SQUARES of currents is twice the
    square of their number. -/
theorem abs_potCov_squares_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 4 ≤ n) (i j : I) :
    |potCov μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2) (fun ξ ↦ f j (ι ξ) ^ 2) -
        2 * g i j ^ 2| ≤ 14 * (T ^ 4 * ε) := by
  have hc2 : wickConst 2 = 2 := by norm_num [wickConst]
  have hc4 : wickConst 4 = 10 := by norm_num [wickConst]
  have m1 := fun i : I ↦ mean_of_list hι H [i, i]
    (A := fun ξ ↦ f i (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_two g i) hc2
  have m2 := mean_of_list hι H [i, i, j, j]
    (A := fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_four g i j) hc4
  have hg := H.entry
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at m1 m2
  have p1 := near_mul (m1 i).1 (m1 j).1 (m1 i).2 (hg j j)
  have e1 : T ^ 2 * (2 * (T ^ 2 * ε)) + 2 * (T ^ 2 * ε) * T ^ 2 = 4 * (T ^ 4 * ε) := by ring
  rw [e1] at p1
  have p2 := m2.1
  unfold potCov
  rw [abs_le] at p1 p2 ⊢
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

/-- **(5) `abs_potCum3_squares_sub_le`.** THE THIRD CUMULANT OF THREE SQUARES of currents is eight
    times their triangle. -/
theorem abs_potCum3_squares_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 6 ≤ n) (i j k : I) :
    |potCum3 μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2) (fun ξ ↦ f j (ι ξ) ^ 2)
          (fun ξ ↦ f k (ι ξ) ^ 2) -
        8 * (g i j * g j k * g i k)| ≤ 104 * (T ^ 6 * ε) := by
  have hc2 : wickConst 2 = 2 := by norm_num [wickConst]
  have hc4 : wickConst 4 = 10 := by norm_num [wickConst]
  have hc6 : wickConst 6 = 56 := by norm_num [wickConst]
  have m1 := fun i : I ↦ mean_of_list hι H [i, i]
    (A := fun ξ ↦ f i (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_two g i) hc2
  have m2 := fun i j : I ↦ mean_of_list hι H [i, i, j, j]
    (A := fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_four g i j) hc4
  have m3 := mean_of_list hι H [i, i, j, j, k, k]
    (A := fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2 * f k (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_six g i j k) hc6
  have hg := H.entry
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at m1 m2 m3
  -- a pair times a single
  have p := fun i j k : I ↦ near_mul (m2 i j).1 (m1 k).1 (m2 i j).2 (hg k k)
  have e1 : T ^ 4 * (2 * (T ^ 2 * ε)) + 10 * (T ^ 4 * ε) * T ^ 2 = 12 * (T ^ 6 * ε) := by ring
  -- three singles
  have q1 := near_mul (m1 i).1 (m1 j).1 (m1 i).2 (hg j j)
  have q2 : |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2) *
      potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f j (ι ξ) ^ 2)| ≤ T ^ 2 * T ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul (m1 i).2 (m1 j).2 (abs_nonneg _) (sq_nonneg T)
  have q := near_mul q1 (m1 k).1 q2 (hg k k)
  have e2 : T ^ 2 * T ^ 2 * (2 * (T ^ 2 * ε)) +
      (T ^ 2 * (2 * (T ^ 2 * ε)) + 2 * (T ^ 2 * ε) * T ^ 2) * T ^ 2 = 6 * (T ^ 6 * ε) := by ring
  rw [e2] at q
  have p1 := p i j k
  have p2 := p i k j
  have p3 := p j k i
  rw [e1] at p1 p2 p3
  have p0 := m3.1
  unfold potCum3
  rw [abs_le] at p0 p1 p2 p3 q ⊢
  constructor <;> linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, q.1, q.2]

/-- **(5) `abs_potCumFour_squares_sub_le`.** THE FOURTH CUMULANT OF FOUR SQUARES of currents is
    sixteen times the sum of the three cycles through their indices. -/
theorem abs_potCumFour_squares_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 8 ≤ n) (i j k l : I) :
    |potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2) (fun ξ ↦ f j (ι ξ) ^ 2)
          (fun ξ ↦ f k (ι ξ) ^ 2) (fun ξ ↦ f l (ι ξ) ^ 2) -
        16 * threeCycles g i j k l| ≤ 968 * (T ^ 8 * ε) := by
  have hc2 : wickConst 2 = 2 := by norm_num [wickConst]
  have hc4 : wickConst 4 = 10 := by norm_num [wickConst]
  have hc6 : wickConst 6 = 56 := by norm_num [wickConst]
  have hc8 : wickConst 8 = 400 := by norm_num [wickConst]
  have m1 := fun i : I ↦ mean_of_list hι H [i, i]
    (A := fun ξ ↦ f i (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_two g i) hc2
  have m2 := fun i j : I ↦ mean_of_list hι H [i, i, j, j]
    (A := fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_four g i j) hc4
  have m3 := fun i j k : I ↦ mean_of_list hι H [i, i, j, j, k, k]
    (A := fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2 * f k (ι ξ) ^ 2) (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_six g i j k) hc6
  have m4 := mean_of_list hι H [i, i, j, j, k, k, l, l]
    (A := fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2 * f k (ι ξ) ^ 2 * f l (ι ξ) ^ 2)
    (by simp; omega)
    (fun ξ ↦ by simp only [listProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
                ring) (wickSum_eight g i j k l) hc8
  have hg := H.entry
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at m1 m2 m3 m4
  have hT0 : 0 ≤ T := zero_le_one.trans H.one_le
  -- the size of the pairings of two squares
  have hw : ∀ i j, |g i i * g j j + 2 * g i j ^ 2| ≤ 3 * T ^ 4 := fun i j ↦ by
    have k1 : |g i i * g j j| ≤ T ^ 2 * T ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul (hg i i) (hg j j) (abs_nonneg _) (sq_nonneg T)
    have k2 : |g i j ^ 2| ≤ T ^ 2 * T ^ 2 := by
      rw [pow_two (g i j), abs_mul]
      exact mul_le_mul (hg i j) (hg i j) (abs_nonneg _) (sq_nonneg T)
    have k3 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    rw [k3] at k1 k2
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  -- three squares times one
  have p := fun i j k l : I ↦ near_mul (m3 i j k).1 (m1 l).1 (m3 i j k).2 (hg l l)
  have e1 : T ^ 6 * (2 * (T ^ 2 * ε)) + 56 * (T ^ 6 * ε) * T ^ 2 = 58 * (T ^ 8 * ε) := by ring
  -- two squares times two
  have q := fun i j k l : I ↦ near_mul (m2 i j).1 (m2 k l).1 (m2 i j).2 (hw k l)
  have e2 : T ^ 4 * (10 * (T ^ 4 * ε)) + 10 * (T ^ 4 * ε) * (3 * T ^ 4) = 40 * (T ^ 8 * ε) := by
    ring
  -- two squares times one times one
  have r1 := fun i j k : I ↦ near_mul (m2 i j).1 (m1 k).1 (m2 i j).2 (hg k k)
  have r2 : ∀ i j k : I, |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2 * f j (ι ξ) ^ 2) *
      potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f k (ι ξ) ^ 2)| ≤ T ^ 4 * T ^ 2 := fun i j k ↦ by
    rw [abs_mul]
    exact mul_le_mul (m2 i j).2 (m1 k).2 (abs_nonneg _) (pow_nonneg hT0 4)
  have r := fun i j k l : I ↦ near_mul (r1 i j k) (m1 l).1 (r2 i j k) (hg l l)
  have e3 : T ^ 4 * T ^ 2 * (2 * (T ^ 2 * ε)) +
      (T ^ 4 * (2 * (T ^ 2 * ε)) + 10 * (T ^ 4 * ε) * T ^ 2) * T ^ 2 = 14 * (T ^ 8 * ε) := by ring
  -- four singles
  have s1 := near_mul (m1 i).1 (m1 j).1 (m1 i).2 (hg j j)
  have s2 : |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2) *
      potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f j (ι ξ) ^ 2)| ≤ T ^ 2 * T ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul (m1 i).2 (m1 j).2 (abs_nonneg _) (sq_nonneg T)
  have s3 := near_mul s1 (m1 k).1 s2 (hg k k)
  have s4 : |potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f i (ι ξ) ^ 2) *
      potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f j (ι ξ) ^ 2) *
      potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ f k (ι ξ) ^ 2)| ≤ T ^ 2 * T ^ 2 * T ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul s2 (m1 k).2 (abs_nonneg _) (mul_nonneg (sq_nonneg T) (sq_nonneg T))
  have s := near_mul s3 (m1 l).1 s4 (hg l l)
  have e4 : T ^ 2 * T ^ 2 * T ^ 2 * (2 * (T ^ 2 * ε)) +
      (T ^ 2 * T ^ 2 * (2 * (T ^ 2 * ε)) +
        (T ^ 2 * (2 * (T ^ 2 * ε)) + 2 * (T ^ 2 * ε) * T ^ 2) * T ^ 2) * T ^ 2 =
      8 * (T ^ 8 * ε) := by ring
  rw [e4] at s
  have p1 := p i j k l
  have p2 := p i j l k
  have p3 := p i k l j
  have p4 := p j k l i
  have q1 := q i j k l
  have q2 := q i k j l
  have q3 := q i l j k
  have r3 := r i j k l
  have r4 := r i k j l
  have r5 := r i l j k
  have r6 := r j k i l
  have r7 := r j l i k
  have r8 := r k l i j
  rw [e1] at p1 p2 p3 p4
  rw [e2] at q1 q2 q3
  rw [e3] at r3 r4 r5 r6 r7 r8
  have p0 := m4.1
  unfold potCumFour
  unfold threeCycles at p0 ⊢
  rw [abs_le] at p0 p1 p2 p3 p4 q1 q2 q3 r3 r4 r5 r6 r7 r8 s ⊢
  constructor <;>
    linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, q1.1, q1.2, q2.1, q2.2,
      q3.1, q3.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, r7.1, r7.2, r8.1, r8.2, s.1,
      s.2]

end Squares


/-! ## Section 6. The cumulants are linear in each function -/

section Linear

variable {Ω : Type*} [MeasurableSpace Ω]

theorem bddMeas_finsetSum {I : Type*} {A : I → Ω → ℝ} (hA : ∀ i, BddMeas (A i)) (s : Finset I) :
    BddMeas fun ξ ↦ ∑ i ∈ s, A i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bddMeas_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact bddMeas_add (hA i) ih

/-- A functional of bounded measurable functions that takes `c A + A'` to `c` times its value at
    `A` plus its value at `A'` is linear on finite sums. -/
theorem linear_sum {I : Type*} {Λ : (Ω → ℝ) → ℝ}
    (h1 : ∀ (c : ℝ) (A A' : Ω → ℝ), BddMeas A → BddMeas A' →
      Λ (fun ξ ↦ c * A ξ + A' ξ) = c * Λ A + Λ A')
    (s : Finset I) (α : I → ℝ) {A : I → Ω → ℝ} (hA : ∀ i, BddMeas (A i)) :
    Λ (fun ξ ↦ ∑ i ∈ s, α i * A i ξ) = ∑ i ∈ s, α i * Λ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h2 := h1 (-1) _ _ (bddMeas_const (Ω := Ω) 0) (bddMeas_const (Ω := Ω) 0)
    have e : (fun _ : Ω ↦ (-1 : ℝ) * 0 + 0) = fun _ ↦ 0 := funext fun _ ↦ by norm_num
    rw [e] at h2
    simp only [Finset.sum_empty]
    linarith
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [h1 (α i) _ _ (hA i) (bddMeas_finsetSum (fun j ↦ bddMeas_const_mul (α j) (hA j)) s), ih]

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {Ψ : Ω → ℝ}

theorem potCov_mul_add (hΨ : BddMeas Ψ) {A A' C : Ω → ℝ} (hA : BddMeas A) (hA' : BddMeas A')
    (hC : BddMeas C) (c : ℝ) :
    potCov μ Ψ (fun ξ ↦ c * A ξ + A' ξ) C = c * potCov μ Ψ A C + potCov μ Ψ A' C := by
  have m2 : potMean μ Ψ (fun ξ ↦ (c * A ξ + A' ξ) * C ξ) =
      c * potMean μ Ψ (fun ξ ↦ A ξ * C ξ) + potMean μ Ψ fun ξ ↦ A' ξ * C ξ := by
    rw [← potMean_mul_add μ hΨ (bddMeas_mul hA hC) (bddMeas_mul hA' hC)]
    refine congrArg _ (funext fun ξ ↦ ?_)
    ring
  unfold potCov
  rw [m2, potMean_mul_add μ hΨ hA hA']
  ring

omit [IsProbabilityMeasure μ] in
theorem potCov_symm (A C : Ω → ℝ) : potCov μ Ψ A C = potCov μ Ψ C A := by
  have h : (fun ξ ↦ A ξ * C ξ) = fun ξ ↦ C ξ * A ξ := funext fun ξ ↦ mul_comm _ _
  unfold potCov
  rw [h, mul_comm]

theorem potCumFour_mul_add (hΨ : BddMeas Ψ) {A A' C D E : Ω → ℝ} (hA : BddMeas A)
    (hA' : BddMeas A') (hC : BddMeas C) (hD : BddMeas D) (hE : BddMeas E) (c : ℝ) :
    potCumFour μ Ψ (fun ξ ↦ c * A ξ + A' ξ) C D E =
      c * potCumFour μ Ψ A C D E + potCumFour μ Ψ A' C D E := by
  have key : ∀ {X X' Z : Ω → ℝ}, BddMeas X → BddMeas X' → (∀ ξ, Z ξ = c * X ξ + X' ξ) →
      potMean μ Ψ Z = c * potMean μ Ψ X + potMean μ Ψ X' := fun {X X' Z} hX hX' hZ ↦ by
    rw [funext hZ, potMean_mul_add μ hΨ hX hX']
  have m4 := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * C ξ * D ξ * E ξ)
    (bddMeas_mul (bddMeas_mul (bddMeas_mul hA hC) hD) hE)
    (bddMeas_mul (bddMeas_mul (bddMeas_mul hA' hC) hD) hE) fun ξ ↦ by ring
  have m3a := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * C ξ * D ξ)
    (bddMeas_mul (bddMeas_mul hA hC) hD) (bddMeas_mul (bddMeas_mul hA' hC) hD) fun ξ ↦ by ring
  have m3b := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * C ξ * E ξ)
    (bddMeas_mul (bddMeas_mul hA hC) hE) (bddMeas_mul (bddMeas_mul hA' hC) hE) fun ξ ↦ by ring
  have m3c := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * D ξ * E ξ)
    (bddMeas_mul (bddMeas_mul hA hD) hE) (bddMeas_mul (bddMeas_mul hA' hD) hE) fun ξ ↦ by ring
  have m2a := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * C ξ) (bddMeas_mul hA hC)
    (bddMeas_mul hA' hC) fun ξ ↦ by ring
  have m2b := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * D ξ) (bddMeas_mul hA hD)
    (bddMeas_mul hA' hD) fun ξ ↦ by ring
  have m2c := key (Z := fun ξ ↦ (c * A ξ + A' ξ) * E ξ) (bddMeas_mul hA hE)
    (bddMeas_mul hA' hE) fun ξ ↦ by ring
  have m1 := key (Z := fun ξ ↦ c * A ξ + A' ξ) hA hA' fun _ ↦ rfl
  unfold potCumFour
  rw [m4, m3a, m3b, m3c, m2a, m2b, m2c, m1]
  ring

omit [IsProbabilityMeasure μ] in
theorem potCumFour_rotate_three (A C D E : Ω → ℝ) :
    potCumFour μ Ψ A C D E = potCumFour μ Ψ E A C D :=
  (potCumFour_rotate μ E A C D).symm

/-- **(6) `potCumFour_sums`.** The fourth cumulant of four finite sums. -/
theorem potCumFour_sums (hΨ : BddMeas Ψ) {I : Type*} {A : I → Ω → ℝ} (hA : ∀ i, BddMeas (A i))
    (s₁ s₂ s₃ s₄ : Finset I) (α₁ α₂ α₃ α₄ : I → ℝ) :
    potCumFour μ Ψ (fun ξ ↦ ∑ i ∈ s₁, α₁ i * A i ξ) (fun ξ ↦ ∑ i ∈ s₂, α₂ i * A i ξ)
        (fun ξ ↦ ∑ i ∈ s₃, α₃ i * A i ξ) (fun ξ ↦ ∑ i ∈ s₄, α₄ i * A i ξ) =
      ∑ i ∈ s₁, α₁ i * ∑ j ∈ s₂, α₂ j * ∑ k ∈ s₃, α₃ k * ∑ l ∈ s₄, α₄ l *
        potCumFour μ Ψ (A i) (A j) (A k) (A l) := by
  have hQ : ∀ (s : Finset I) (α : I → ℝ), BddMeas fun ξ ↦ ∑ i ∈ s, α i * A i ξ := fun s α ↦
    bddMeas_finsetSum (fun j ↦ bddMeas_const_mul (α j) (hA j)) s
  rw [linear_sum (Λ := fun X ↦ potCumFour μ Ψ X (fun ξ ↦ ∑ i ∈ s₂, α₂ i * A i ξ)
    (fun ξ ↦ ∑ i ∈ s₃, α₃ i * A i ξ) (fun ξ ↦ ∑ i ∈ s₄, α₄ i * A i ξ))
    (fun c _ _ h h' ↦ potCumFour_mul_add μ hΨ h h' (hQ s₂ α₂) (hQ s₃ α₃) (hQ s₄ α₄) c) s₁ α₁ hA]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [potCumFour_rotate,
    linear_sum (Λ := fun X ↦ potCumFour μ Ψ X (fun ξ ↦ ∑ i ∈ s₃, α₃ i * A i ξ)
    (fun ξ ↦ ∑ i ∈ s₄, α₄ i * A i ξ) (A i))
    (fun c _ _ h h' ↦ potCumFour_mul_add μ hΨ h h' (hQ s₃ α₃) (hQ s₄ α₄) (hA i) c) s₂ α₂ hA]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [potCumFour_rotate,
    linear_sum (Λ := fun X ↦ potCumFour μ Ψ X (fun ξ ↦ ∑ i ∈ s₄, α₄ i * A i ξ) (A i) (A j))
    (fun c _ _ h h' ↦ potCumFour_mul_add μ hΨ h h' (hQ s₄ α₄) (hA i) (hA j) c) s₃ α₃ hA]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  rw [potCumFour_rotate,
    linear_sum (Λ := fun X ↦ potCumFour μ Ψ X (A i) (A j) (A k))
    (fun c _ _ h h' ↦ potCumFour_mul_add μ hΨ h h' (hA i) (hA j) (hA k) c) s₄ α₄ hA]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg _ (potCumFour_rotate_three μ _ _ _ _).symm

/-- **(6) `potCov_sums`.** The covariance of two finite sums. -/
theorem potCov_sums (hΨ : BddMeas Ψ) {I : Type*} {A : I → Ω → ℝ} (hA : ∀ i, BddMeas (A i))
    (s₁ s₂ : Finset I) (α₁ α₂ : I → ℝ) :
    potCov μ Ψ (fun ξ ↦ ∑ i ∈ s₁, α₁ i * A i ξ) (fun ξ ↦ ∑ i ∈ s₂, α₂ i * A i ξ) =
      ∑ i ∈ s₁, α₁ i * ∑ j ∈ s₂, α₂ j * potCov μ Ψ (A i) (A j) := by
  have hQ : ∀ (s : Finset I) (α : I → ℝ), BddMeas fun ξ ↦ ∑ i ∈ s, α i * A i ξ := fun s α ↦
    bddMeas_finsetSum (fun j ↦ bddMeas_const_mul (α j) (hA j)) s
  rw [linear_sum (Λ := fun X ↦ potCov μ Ψ X fun ξ ↦ ∑ i ∈ s₂, α₂ i * A i ξ)
    (fun c _ _ h h' ↦ potCov_mul_add μ hΨ h h' (hQ s₂ α₂) c) s₁ α₁ hA]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [potCov_symm, linear_sum (Λ := fun X ↦ potCov μ Ψ X (A i))
    (fun c _ _ h h' ↦ potCov_mul_add μ hΨ h h' (hA i) c) s₂ α₂ hA]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (potCov_symm μ _ _)

end Linear

/-! ## Section 7. Quadratic observables, and observables that are quadratic up to a small
error -/

section Cumulants

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Ψ : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem bddMeas_of_shift {n : ℕ} {a c : ℝ} {A : Ω → ℝ}
    (h : MomentLe μ Ψ n a fun ξ ↦ A ξ - c) : BddMeas A := by
  have h1 := bddMeas_add h.meas (bddMeas_const (Ω := Ω) c)
  have e : (fun ξ ↦ A ξ - c + c) = A := funext fun ξ ↦ sub_add_cancel _ _
  rwa [e] at h1

/-- **(7) `abs_potCov_le_moment`.** The covariance of two functions, each near a number in the
    moment norm. -/
theorem abs_potCov_le_moment (hΨ : BddMeas Ψ) {n : ℕ} (hn : 2 ≤ n) {A C : Ω → ℝ}
    {a₁ a₂ c₁ c₂ : ℝ} (h₁ : MomentLe μ Ψ n a₁ fun ξ ↦ A ξ - c₁)
    (h₂ : MomentLe μ Ψ n a₂ fun ξ ↦ C ξ - c₂) : |potCov μ Ψ A C| ≤ 2 * (a₁ * a₂) := by
  rw [← potCov_shift μ hΨ (bddMeas_of_shift μ h₁) (bddMeas_of_shift μ h₂) c₁ c₂]
  have hn0 : 0 < n := by omega
  have m1 := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd)
    [((fun ξ ↦ A ξ - c₁), a₁)] (by simpa using h₁) (by simp; omega)
  have m2 := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd)
    [((fun ξ ↦ C ξ - c₂), a₂)] (by simpa using h₂) (by simp; omega)
  have m12 := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd)
    [((fun ξ ↦ A ξ - c₁), a₁), ((fun ξ ↦ C ξ - c₂), a₂)] (by simpa using ⟨h₁, h₂⟩)
    (by simp; omega)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at m1 m2 m12
  have p : |potMean μ Ψ (fun ξ ↦ A ξ - c₁) * potMean μ Ψ (fun ξ ↦ C ξ - c₂)| ≤ a₁ * a₂ := by
    rw [abs_mul]
    exact mul_le_mul m1 m2 (abs_nonneg _) h₁.nonneg
  unfold potCov
  rw [abs_le] at m12 p ⊢
  constructor <;> linarith [m12.1, m12.2, p.1, p.2]

/-- **(7) `abs_potCum3_le_moment`.** The third cumulant of three functions, each near a number in
    the moment norm. -/
theorem abs_potCum3_le_moment (hΨ : BddMeas Ψ) {n : ℕ} (hn : 3 ≤ n) {A C D : Ω → ℝ}
    {a₁ a₂ a₃ c₁ c₂ c₃ : ℝ} (h₁ : MomentLe μ Ψ n a₁ fun ξ ↦ A ξ - c₁)
    (h₂ : MomentLe μ Ψ n a₂ fun ξ ↦ C ξ - c₂) (h₃ : MomentLe μ Ψ n a₃ fun ξ ↦ D ξ - c₃) :
    |potCum3 μ Ψ A C D| ≤ 6 * (a₁ * a₂ * a₃) := by
  rw [← potCum3_shift μ hΨ (bddMeas_of_shift μ h₁) (bddMeas_of_shift μ h₂)
    (bddMeas_of_shift μ h₃) c₁ c₂ c₃]
  have hn0 : 0 < n := by omega
  have one : ∀ {X : Ω → ℝ} {x : ℝ}, MomentLe μ Ψ n x X → |potMean μ Ψ X| ≤ x := by
    intro X x hX
    have h := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd) [(X, x)]
      (by simpa using hX) (by simp; omega)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h
  have two : ∀ {X Y : Ω → ℝ} {x y : ℝ}, MomentLe μ Ψ n x X → MomentLe μ Ψ n y Y →
      |potMean μ Ψ fun ξ ↦ X ξ * Y ξ| ≤ x * y := by
    intro X Y x y hX hY
    have h := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd) [(X, x), (Y, y)]
      (by simpa using ⟨hX, hY⟩) (by simp; omega)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h
  have three := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd)
    [((fun ξ ↦ A ξ - c₁), a₁), ((fun ξ ↦ C ξ - c₂), a₂), ((fun ξ ↦ D ξ - c₃), a₃)]
    (by simpa using ⟨h₁, h₂, h₃⟩) (by simp; omega)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] at three
  have mul : ∀ {u v x y : ℝ}, |u| ≤ x → |v| ≤ y → |u * v| ≤ x * y := by
    intro u v x y hu hv
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = a₁ * a₂ * a₃ := ⟨_, rfl⟩
  have cast : ∀ {u x : ℝ}, |u| ≤ x → x = P → |u| ≤ P := fun h e ↦ e ▸ h
  have p0 := cast three hP.symm
  have p1 := cast (mul (two h₁ h₂) (one h₃)) (by rw [hP])
  have p2 := cast (mul (two h₁ h₃) (one h₂)) (by rw [hP]; ring)
  have p3 := cast (mul (two h₂ h₃) (one h₁)) (by rw [hP]; ring)
  have p4 := cast (mul (mul (one h₁) (one h₂)) (one h₃)) hP.symm
  rw [← hP]
  unfold potCum3
  rw [abs_le] at p0 p1 p2 p3 p4 ⊢
  constructor <;>
    linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]

/-- **(7) `abs_potCumFour_le_moment`.** The fourth cumulant of four functions, each near a number
    in the moment norm. -/
theorem abs_potCumFour_le_moment (hΨ : BddMeas Ψ) {n : ℕ} (hn : 4 ≤ n) {A C D E : Ω → ℝ}
    {a₁ a₂ a₃ a₄ c₁ c₂ c₃ c₄ : ℝ} (h₁ : MomentLe μ Ψ n a₁ fun ξ ↦ A ξ - c₁)
    (h₂ : MomentLe μ Ψ n a₂ fun ξ ↦ C ξ - c₂) (h₃ : MomentLe μ Ψ n a₃ fun ξ ↦ D ξ - c₃)
    (h₄ : MomentLe μ Ψ n a₄ fun ξ ↦ E ξ - c₄) :
    |potCumFour μ Ψ A C D E| ≤ 26 * (a₁ * a₂ * a₃ * a₄) := by
  rw [← potCumFour_shift μ hΨ (bddMeas_of_shift μ h₁) (bddMeas_of_shift μ h₂)
    (bddMeas_of_shift μ h₃) (bddMeas_of_shift μ h₄) c₁ c₂ c₃ c₄]
  have hn0 : 0 < n := by omega
  -- the means of the products of one, two, three and four of the functions
  have one : ∀ {X : Ω → ℝ} {x : ℝ}, MomentLe μ Ψ n x X → |potMean μ Ψ X| ≤ x := by
    intro X x hX
    have h := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd) [(X, x)]
      (by simpa using hX) (by simp; omega)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h
  have two : ∀ {X Y : Ω → ℝ} {x y : ℝ}, MomentLe μ Ψ n x X → MomentLe μ Ψ n y Y →
      |potMean μ Ψ fun ξ ↦ X ξ * Y ξ| ≤ x * y := by
    intro X Y x y hX hY
    have h := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd) [(X, x), (Y, y)]
      (by simpa using ⟨hX, hY⟩) (by simp; omega)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h
  have three : ∀ {X Y Z : Ω → ℝ} {x y z : ℝ}, MomentLe μ Ψ n x X → MomentLe μ Ψ n y Y →
      MomentLe μ Ψ n z Z → |potMean μ Ψ fun ξ ↦ X ξ * Y ξ * Z ξ| ≤ x * y * z := by
    intro X Y Z x y z hX hY hZ
    have h := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd)
      [(X, x), (Y, y), (Z, z)] (by simpa using ⟨hX, hY, hZ⟩) (by simp; omega)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] using h
  have four := abs_potMean_prod_le μ hΨ hn0 (A := Prod.fst) (S := Prod.snd)
    [((fun ξ ↦ A ξ - c₁), a₁), ((fun ξ ↦ C ξ - c₂), a₂), ((fun ξ ↦ D ξ - c₃), a₃),
      ((fun ξ ↦ E ξ - c₄), a₄)] (by simpa using ⟨h₁, h₂, h₃, h₄⟩) (by simp; omega)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] at four
  have mul : ∀ {u v x y : ℝ}, |u| ≤ x → |v| ≤ y → |u * v| ≤ x * y := by
    intro u v x y hu hv
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = a₁ * a₂ * a₃ * a₄ := ⟨_, rfl⟩
  have cast : ∀ {u x : ℝ}, |u| ≤ x → x = P → |u| ≤ P := fun h e ↦ e ▸ h
  have p0 := cast four hP.symm
  -- three functions and one
  have p1 := cast (mul (three h₁ h₂ h₃) (one h₄)) (by rw [hP])
  have p2 := cast (mul (three h₁ h₂ h₄) (one h₃)) (by rw [hP]; ring)
  have p3 := cast (mul (three h₁ h₃ h₄) (one h₂)) (by rw [hP]; ring)
  have p4 := cast (mul (three h₂ h₃ h₄) (one h₁)) (by rw [hP]; ring)
  -- two functions and two
  have q1 := cast (mul (two h₁ h₂) (two h₃ h₄)) (by rw [hP]; ring)
  have q2 := cast (mul (two h₁ h₃) (two h₂ h₄)) (by rw [hP]; ring)
  have q3 := cast (mul (two h₁ h₄) (two h₂ h₃)) (by rw [hP]; ring)
  -- two functions, one and one
  have r1 := cast (mul (mul (two h₁ h₂) (one h₃)) (one h₄)) (by rw [hP])
  have r2 := cast (mul (mul (two h₁ h₃) (one h₂)) (one h₄)) (by rw [hP]; ring)
  have r3 := cast (mul (mul (two h₁ h₄) (one h₂)) (one h₃)) (by rw [hP]; ring)
  have r4 := cast (mul (mul (two h₂ h₃) (one h₁)) (one h₄)) (by rw [hP]; ring)
  have r5 := cast (mul (mul (two h₂ h₄) (one h₁)) (one h₃)) (by rw [hP]; ring)
  have r6 := cast (mul (mul (two h₃ h₄) (one h₁)) (one h₂)) (by rw [hP]; ring)
  -- the four functions one by one
  have s := cast (mul (mul (mul (one h₁) (one h₂)) (one h₃)) (one h₄)) hP.symm
  rw [← hP]
  unfold potCumFour
  rw [abs_le] at p0 p1 p2 p3 p4 q1 q2 q3 r1 r2 r3 r4 r5 r6 s ⊢
  constructor <;>
    linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, q1.1, q1.2, q2.1, q2.2,
      q3.1, q3.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, s.1,
      s.2]

end Cumulants

/-- **(7) `sqObs`.** The quadratic observable `∑ i ∈ s, α i (f i)²` of the currents. -/
def sqObs {F I : Type*} (f : I → F → ℝ) (s : Finset I) (α : I → ℝ) (u : F) : ℝ :=
  ∑ i ∈ s, α i * f i u ^ 2

theorem abs_weighted_sub_le {I : Type*} (s : Finset I) (α X Y : I → ℝ) {K : ℝ}
    (h : ∀ i, |X i - Y i| ≤ K) :
    |∑ i ∈ s, α i * X i - ∑ i ∈ s, α i * Y i| ≤ (∑ i ∈ s, |α i|) * K := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

section Quadratic

variable {F Ω I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F} {Φ : F → ℝ} {f : I → F → ℝ}
  {B : I → F →L[ℝ] F} {g : I → I → ℝ} {n : ℕ} {T ε : ℝ}

omit [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem bddMeas_sqObs (hι : Continuous ι) (H : LinearMotion μ ι Φ f B g n T ε) (s : Finset I)
    (α : I → ℝ) : BddMeas fun ξ ↦ sqObs f s α (ι ξ) :=
  bddMeas_finsetSum (fun i ↦ bddMeas_const_mul (α i)
    (bddMeas_values (h := fun u ↦ f i u ^ 2) hι ((H.smooth i).continuous.pow 2))) s

omit [SecondCountableTopology Ω] in
/-- **(7) `momentLe_sqObs`.** THE SIZE OF A QUADRATIC OBSERVABLE: its fourth moment norm is at
    most the sum of the sizes of its weights times `T ^ 2`. -/
theorem momentLe_sqObs (hι : Continuous ι) (H : LinearMotion μ ι Φ f B g 8 T ε) (s : Finset I)
    (α : I → ℝ) :
    MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 ((∑ i ∈ s, |α i|) * T ^ 2) fun ξ ↦ sqObs f s α (ι ξ) := by
  have hΨ : BddMeas fun ξ ↦ Φ (ι ξ) := bddMeas_values hι H.pot.continuous
  have hT0 : 0 < T := zero_lt_one.trans_le H.one_le
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ i ∈ s, |α i| := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [← hW]
  rcases hW0.eq_or_lt with h0 | hα
  · -- all the weights are zero
    have hz0 : ∑ i ∈ s, |α i| = 0 := hW.symm.trans h0.symm
    have hz : ∀ i ∈ s, α i = 0 := fun i hi ↦ abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (α i)).mp hz0 i hi)
    have e0 : ∀ ξ, sqObs f s α (ι ξ) = 0 := fun ξ ↦
      Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
    have e1 : (fun ξ ↦ |sqObs f s α (ι ξ)| ^ 4) = fun _ : Ω ↦ (0 : ℝ) := funext fun ξ ↦ by
      rw [e0 ξ, abs_zero]
      norm_num
    refine ⟨bddMeas_sqObs hι H s α, mul_nonneg hW0 (sq_nonneg T), ?_⟩
    rw [e1, potMean_const μ hΨ, ← h0]
    norm_num
  have hA : ∀ i, BddMeas fun ξ ↦ |f i (ι ξ)| ^ 8 := fun i ↦ bddMeas_abs_pow (H.size i).meas 8
  have cS := bddMeas_finsetSum (fun i ↦ bddMeas_const_mul |α i| (hA i)) s
  refine ⟨bddMeas_sqObs hι H s α, mul_nonneg hα.le (sq_nonneg T), ?_⟩
  -- the fourth power of the observable is at most a weighted mean of the eighth powers
  have k0 : ∀ ξ, |(|sqObs f s α (ι ξ)| ^ 4)| ≤
      0 + W ^ 3 * ∑ i ∈ s, |α i| * |f i (ι ξ)| ^ 8 := by
    intro ξ
    rw [zero_add, abs_of_nonneg (pow_nonneg (abs_nonneg _) 4)]
    have k1 : |sqObs f s α (ι ξ)| ≤ W * ∑ i ∈ s, |α i| / W * f i (ι ξ) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (f i (ι ξ))), ← mul_assoc,
        mul_div_cancel₀ _ hα.ne']
    have k2 := Real.pow_arith_mean_le_arith_mean_pow s (fun i ↦ |α i| / W)
      (fun i ↦ f i (ι ξ) ^ 2) (fun i _ ↦ div_nonneg (abs_nonneg _) hα.le)
      (by rw [← Finset.sum_div, ← hW, div_self hα.ne']) (fun i _ ↦ sq_nonneg _) 4
    refine (pow_le_pow_left₀ (abs_nonneg _) k1 4).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left k2 (pow_pos hα 4).le).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e1 : |f i (ι ξ)| ^ 8 = (f i (ι ξ) ^ 2) ^ 4 := by
      rw [← sq_abs (f i (ι ξ)), ← pow_mul]
    rw [e1]
    field_simp
  have key := abs_potMean_le_of_abs_le_add μ hΨ (bddMeas_abs_pow (bddMeas_sqObs hι H s α) 4) cS k0
  rw [zero_add] at key
  refine (le_abs_self _).trans (key.trans ?_)
  have h1 := linear_sum (Λ := potMean μ fun ξ ↦ Φ (ι ξ))
    (fun c _ _ h h' ↦ potMean_mul_add μ hΨ h h' c) s (fun i ↦ |α i|) hA
  rw [h1]
  have h2 : ∑ i ∈ s, |α i| * potMean μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ |f i (ι ξ)| ^ 8) ≤
      W * T ^ 8 := by
    rw [hW, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (H.size i).moment (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h2 (pow_pos hα 3).le).trans (le_of_eq ?_)
  ring

/-- **(7) `abs_potCov_sqObs_sub_le`.** THE COVARIANCE OF TWO QUADRATIC OBSERVABLES. -/
theorem abs_potCov_sqObs_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 4 ≤ n) (s₁ s₂ : Finset I)
    (α₁ α₂ : I → ℝ) :
    |potCov μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ sqObs f s₁ α₁ (ι ξ))
          (fun ξ ↦ sqObs f s₂ α₂ (ι ξ)) -
        ∑ i ∈ s₁, α₁ i * ∑ j ∈ s₂, α₂ j * (2 * g i j ^ 2)| ≤
      (∑ i ∈ s₁, |α₁ i|) * ((∑ j ∈ s₂, |α₂ j|) * (14 * (T ^ 4 * ε))) := by
  have hA : ∀ i, BddMeas fun ξ ↦ f i (ι ξ) ^ 2 := fun i ↦
    bddMeas_values (h := fun u ↦ f i u ^ 2) hι ((H.smooth i).continuous.pow 2)
  have h := potCov_sums μ (bddMeas_values hι H.pot.continuous) (A := fun i ξ ↦ f i (ι ξ) ^ 2) hA
    s₁ s₂ α₁ α₂
  unfold sqObs
  rw [h]
  exact abs_weighted_sub_le s₁ α₁ _ _ fun i ↦ abs_weighted_sub_le s₂ α₂ _ _ fun j ↦
    abs_potCov_squares_sub_le hι H hn i j

/-- **(7) `abs_potCumFour_sqObs_sub_le`.** THE FOURTH CUMULANT OF FOUR QUADRATIC OBSERVABLES. -/
theorem abs_potCumFour_sqObs_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 8 ≤ n) (s₁ s₂ s₃ s₄ : Finset I)
    (α₁ α₂ α₃ α₄ : I → ℝ) :
    |potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ sqObs f s₁ α₁ (ι ξ))
          (fun ξ ↦ sqObs f s₂ α₂ (ι ξ)) (fun ξ ↦ sqObs f s₃ α₃ (ι ξ))
          (fun ξ ↦ sqObs f s₄ α₄ (ι ξ)) -
        ∑ i ∈ s₁, α₁ i * ∑ j ∈ s₂, α₂ j * ∑ k ∈ s₃, α₃ k * ∑ l ∈ s₄, α₄ l *
          (16 * threeCycles g i j k l)| ≤
      (∑ i ∈ s₁, |α₁ i|) * ((∑ j ∈ s₂, |α₂ j|) * ((∑ k ∈ s₃, |α₃ k|) * ((∑ l ∈ s₄, |α₄ l|) *
        (968 * (T ^ 8 * ε))))) := by
  have hA : ∀ i, BddMeas fun ξ ↦ f i (ι ξ) ^ 2 := fun i ↦
    bddMeas_values (h := fun u ↦ f i u ^ 2) hι ((H.smooth i).continuous.pow 2)
  have h := potCumFour_sums μ (bddMeas_values hι H.pot.continuous)
    (A := fun i ξ ↦ f i (ι ξ) ^ 2) hA s₁ s₂ s₃ s₄ α₁ α₂ α₃ α₄
  unfold sqObs
  rw [h]
  exact abs_weighted_sub_le s₁ α₁ _ _ fun i ↦ abs_weighted_sub_le s₂ α₂ _ _ fun j ↦
    abs_weighted_sub_le s₃ α₃ _ _ fun k ↦ abs_weighted_sub_le s₄ α₄ _ _ fun l ↦
      abs_potCumFour_squares_sub_le hι H hn i j k l

/-- **(7) `NearQuad`.** AN OBSERVABLE THAT IS QUADRATIC IN THE CURRENTS UP TO A SMALL ERROR: in the
    fourth moment norm it is a number `c` plus the quadratic observable of the weights `α` within
    `ρ`, and the quadratic observable is at most `q`. -/
structure NearQuad (μ : Measure Ω) (ι : Ω → F) (Φ : F → ℝ) (f : I → F → ℝ) (s : Finset I)
    (α : I → ℝ) (c ρ q : ℝ) (A : Ω → ℝ) : Prop where
  /-- the observable is near a number plus the quadratic one -/
  near : MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 ρ fun ξ ↦ A ξ - sqObs f s α (ι ξ) - c
  /-- the size of the quadratic observable -/
  size : MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 q fun ξ ↦ sqObs f s α (ι ξ)

omit [SecondCountableTopology Ω] in
/-- The observable itself, near the number. -/
theorem NearQuad.total (hι : Continuous ι) (hΦ : ContDiff ℝ ∞ Φ) {s : Finset I} {α : I → ℝ}
    {c ρ q : ℝ} {A : Ω → ℝ} (h : NearQuad μ ι Φ f s α c ρ q A) :
    MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 (ρ + q) fun ξ ↦ A ξ - c := by
  have h1 := momentLe_add μ (bddMeas_values hι hΦ.continuous) h.near h.size
  have e : (fun ξ ↦ A ξ - sqObs f s α (ι ξ) - c + sqObs f s α (ι ξ)) = fun ξ ↦ A ξ - c :=
    funext fun ξ ↦ by ring
  rwa [e] at h1

omit [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [BorelSpace Ω]
  [IsProbabilityMeasure μ] in
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The quadratic observable, near zero. -/
theorem NearQuad.quad {s : Finset I} {α : I → ℝ} {c ρ q : ℝ} {A : Ω → ℝ}
    (h : NearQuad μ ι Φ f s α c ρ q A) :
    MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 q fun ξ ↦ sqObs f s α (ι ξ) - 0 := by
  simpa only [sub_zero] using h.size

/-- **(7) `abs_potCov_nearQuad_sub_le`.** THE COVARIANCE OF TWO OBSERVABLES THAT ARE QUADRATIC IN
    THE CURRENTS UP TO `ρ`. -/
theorem abs_potCov_nearQuad_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 4 ≤ n) {s₁ s₂ : Finset I}
    {α₁ α₂ : I → ℝ} {c₁ c₂ ρ q : ℝ} {A₁ A₂ : Ω → ℝ}
    (h₁ : NearQuad μ ι Φ f s₁ α₁ c₁ ρ q A₁) (h₂ : NearQuad μ ι Φ f s₂ α₂ c₂ ρ q A₂) :
    |potCov μ (fun ξ ↦ Φ (ι ξ)) A₁ A₂ -
        ∑ i ∈ s₁, α₁ i * ∑ j ∈ s₂, α₂ j * (2 * g i j ^ 2)| ≤
      (∑ i ∈ s₁, |α₁ i|) * ((∑ j ∈ s₂, |α₂ j|) * (14 * (T ^ 4 * ε))) +
        2 * ((ρ + q) ^ 2 - q ^ 2) := by
  have hΨ : BddMeas fun ξ ↦ Φ (ι ξ) := bddMeas_values hι H.pot.continuous
  have hQ := bddMeas_sqObs hι H
  have a₂ := h₂.total hι H.pot
  have split : ∀ {X Q Y : Ω → ℝ} {c : ℝ}, MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 ρ (fun ξ ↦ X ξ - Q ξ - c) →
      BddMeas Q → BddMeas Y → potCov μ (fun ξ ↦ Φ (ι ξ)) X Y = potCov μ (fun ξ ↦ Φ (ι ξ)) Q Y +
        potCov μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ X ξ - Q ξ) Y := by
    intro X Q Y c hX hQ' hY
    have h := potCov_mul_add μ hΨ hQ' (bddMeas_of_shift μ hX) hY 1
    have e1 : (fun ξ ↦ 1 * Q ξ + (X ξ - Q ξ)) = X := funext fun ξ ↦ by ring
    rw [e1, one_mul] at h
    exact h
  have t1 := abs_potCov_le_moment μ hΨ (by norm_num) h₁.near a₂
  have t2 := abs_potCov_le_moment μ hΨ (by norm_num) h₂.near h₁.quad
  have t0 := abs_potCov_sqObs_sub_le hι H hn s₁ s₂ α₁ α₂
  rw [split h₁.near (hQ s₁ α₁) (bddMeas_of_shift μ a₂), potCov_symm μ _ A₂,
    split h₂.near (hQ s₂ α₂) (hQ s₁ α₁),
    potCov_symm μ (fun ξ ↦ sqObs f s₂ α₂ (ι ξ)) fun ξ ↦ sqObs f s₁ α₁ (ι ξ)]
  have e2 : 2 * (ρ * (ρ + q)) + 2 * (ρ * q) = 2 * ((ρ + q) ^ 2 - q ^ 2) := by ring
  rw [← e2]
  rw [abs_le] at t0 t1 t2 ⊢
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2]

/-- **(7) `abs_potCumFour_nearQuad_sub_le`.** THE FOURTH CUMULANT OF FOUR OBSERVABLES THAT ARE
    QUADRATIC IN THE CURRENTS UP TO `ρ`: sixteen times the weighted sum of the three cycles through
    four indices, up to the error of the equation of motion and the error `ρ`. -/
theorem abs_potCumFour_nearQuad_sub_le (hι : Continuous ι)
    (H : LinearMotion μ ι Φ f B g n T ε) (hn : 8 ≤ n) {s₁ s₂ s₃ s₄ : Finset I}
    {α₁ α₂ α₃ α₄ : I → ℝ} {c₁ c₂ c₃ c₄ ρ q : ℝ} {A₁ A₂ A₃ A₄ : Ω → ℝ}
    (h₁ : NearQuad μ ι Φ f s₁ α₁ c₁ ρ q A₁) (h₂ : NearQuad μ ι Φ f s₂ α₂ c₂ ρ q A₂)
    (h₃ : NearQuad μ ι Φ f s₃ α₃ c₃ ρ q A₃) (h₄ : NearQuad μ ι Φ f s₄ α₄ c₄ ρ q A₄) :
    |potCumFour μ (fun ξ ↦ Φ (ι ξ)) A₁ A₂ A₃ A₄ -
        ∑ i ∈ s₁, α₁ i * ∑ j ∈ s₂, α₂ j * ∑ k ∈ s₃, α₃ k * ∑ l ∈ s₄, α₄ l *
          (16 * threeCycles g i j k l)| ≤
      (∑ i ∈ s₁, |α₁ i|) * ((∑ j ∈ s₂, |α₂ j|) * ((∑ k ∈ s₃, |α₃ k|) * ((∑ l ∈ s₄, |α₄ l|) *
        (968 * (T ^ 8 * ε))))) + 26 * ((ρ + q) ^ 4 - q ^ 4) := by
  have hΨ : BddMeas fun ξ ↦ Φ (ι ξ) := bddMeas_values hι H.pot.continuous
  have hQ := bddMeas_sqObs hι H
  have a₂ := h₂.total hι H.pot
  have a₃ := h₃.total hι H.pot
  have a₄ := h₄.total hι H.pot
  have b₂ := bddMeas_of_shift μ a₂
  have b₃ := bddMeas_of_shift μ a₃
  have b₄ := bddMeas_of_shift μ a₄
  have split : ∀ {X Q Y Z W : Ω → ℝ} {c : ℝ},
      MomentLe μ (fun ξ ↦ Φ (ι ξ)) 4 ρ (fun ξ ↦ X ξ - Q ξ - c) → BddMeas Q → BddMeas Y →
      BddMeas Z → BddMeas W → potCumFour μ (fun ξ ↦ Φ (ι ξ)) X Y Z W =
        potCumFour μ (fun ξ ↦ Φ (ι ξ)) Q Y Z W +
          potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ X ξ - Q ξ) Y Z W := by
    intro X Q Y Z W c hX hQ' hY hZ hW
    have h := potCumFour_mul_add μ hΨ hQ' (bddMeas_of_shift μ hX) hY hZ hW 1
    have e1 : (fun ξ ↦ 1 * Q ξ + (X ξ - Q ξ)) = X := funext fun ξ ↦ by ring
    rw [e1, one_mul] at h
    exact h
  -- the four steps from the observables to the quadratic ones
  have t1 := abs_potCumFour_le_moment μ hΨ le_rfl h₁.near a₂ a₃ a₄
  have t2 := abs_potCumFour_le_moment μ hΨ le_rfl h₂.near a₃ a₄ h₁.quad
  have t3 := abs_potCumFour_le_moment μ hΨ le_rfl h₃.near a₄ h₁.quad h₂.quad
  have t4 := abs_potCumFour_le_moment μ hΨ le_rfl h₄.near h₁.quad h₂.quad h₃.quad
  have t0 := abs_potCumFour_sqObs_sub_le hι H hn s₁ s₂ s₃ s₄ α₁ α₂ α₃ α₄
  have e0 : potCumFour μ (fun ξ ↦ Φ (ι ξ)) A₁ A₂ A₃ A₄ =
      potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ sqObs f s₁ α₁ (ι ξ))
          (fun ξ ↦ sqObs f s₂ α₂ (ι ξ)) (fun ξ ↦ sqObs f s₃ α₃ (ι ξ))
          (fun ξ ↦ sqObs f s₄ α₄ (ι ξ)) +
        potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ A₄ ξ - sqObs f s₄ α₄ (ι ξ))
          (fun ξ ↦ sqObs f s₁ α₁ (ι ξ)) (fun ξ ↦ sqObs f s₂ α₂ (ι ξ))
          (fun ξ ↦ sqObs f s₃ α₃ (ι ξ)) +
        potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ A₃ ξ - sqObs f s₃ α₃ (ι ξ)) A₄
          (fun ξ ↦ sqObs f s₁ α₁ (ι ξ)) (fun ξ ↦ sqObs f s₂ α₂ (ι ξ)) +
        potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ A₂ ξ - sqObs f s₂ α₂ (ι ξ)) A₃ A₄
          (fun ξ ↦ sqObs f s₁ α₁ (ι ξ)) +
        potCumFour μ (fun ξ ↦ Φ (ι ξ)) (fun ξ ↦ A₁ ξ - sqObs f s₁ α₁ (ι ξ)) A₂ A₃ A₄ := by
    rw [split h₁.near (hQ s₁ α₁) b₂ b₃ b₄,
      potCumFour_rotate μ (fun ξ ↦ sqObs f s₁ α₁ (ι ξ)) A₂ A₃ A₄,
      split h₂.near (hQ s₂ α₂) b₃ b₄ (hQ s₁ α₁),
      potCumFour_rotate μ (fun ξ ↦ sqObs f s₂ α₂ (ι ξ)) A₃ A₄,
      split h₃.near (hQ s₃ α₃) b₄ (hQ s₁ α₁) (hQ s₂ α₂),
      potCumFour_rotate μ (fun ξ ↦ sqObs f s₃ α₃ (ι ξ)) A₄,
      split h₄.near (hQ s₄ α₄) (hQ s₁ α₁) (hQ s₂ α₂) (hQ s₃ α₃),
      potCumFour_rotate μ (fun ξ ↦ sqObs f s₄ α₄ (ι ξ)) (fun ξ ↦ sqObs f s₁ α₁ (ι ξ))]
  have e1 : 26 * (ρ * (ρ + q) * (ρ + q) * (ρ + q)) + 26 * (ρ * (ρ + q) * (ρ + q) * q) +
      26 * (ρ * (ρ + q) * q * q) + 26 * (ρ * q * q * q) = 26 * ((ρ + q) ^ 4 - q ^ 4) := by ring
  rw [e0, ← e1]
  rw [abs_le] at t0 t1 t2 t3 t4 ⊢
  constructor <;>
    linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

end Quadratic

end

end Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D
