/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D
import Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D

/-!
# The Mayer weights of local weights in mean powers, and the tails of their connected
coefficients

Namespace
`Aperanton.MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D`.

Local weights `w p` on a product of probability spaces, every coordinate in at most `m`
supports.

* `meanPow ν w m p`: the `m`-th root of the integral of `|w p - 1| ^ m`.
* `abs_mayerWt_le_prodWt_meanPow`: the Mayer weight of every set `Q` of plaquettes is at most
  the product of the `meanPow ν w m p` over `Q` in absolute value (Finner's inequality).
* `sum_abs_activity_mayerWt_le_of_bound`, `sum_abs_conn_setZ_card_ge_le_of_bound`: the sum of
  the activities through one coordinate and the tails of the connected coefficients of the
  totals, from numbers `ε p ≥ 0` with `|mayerWt ν w Q| ≤ ∏ p ∈ Q, ε p` for every `Q` and
  `∑ p ∋ c, ε p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate.
* `sum_abs_conn_setZ_card_ge_le_of_meanPow`: the tails with `ε p = meanPow ν w m p`.
* `abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_meanPow`: for such weights on a
  double cover with `n` slabs and on its base,
  `|log ∫ ∏ wf - 2 log ∫ ∏ wh| ≤ (|ιf| + 2 |ιh|) lam am / lam ^ n`.
-/

set_option autoImplicit false

namespace Aperanton.MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D

open MeasureTheory
open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
open Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D
open Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D
open Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D
open Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D

noncomputable section

/-! ## Section 1. From a bound of the Mayer weights to the tails -/

section Bound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- The activities are bounded by the activities of the numbers that bound the Mayer
    weights. -/
theorem abs_activity_mayerWt_le_of_bound (ν : Measure E) {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} {ε : P → ℝ}
    (hQ : ∀ Q : Finset P, |mayerWt ν w Q| ≤ prodWt ε Q) (X : Finset ι) :
    |activity supp (mayerWt ν w) X| ≤ activity supp (prodWt ε) X := by
  unfold activity
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ ↦ hQ C)

/-- **THE SUM OF THE ACTIVITIES THROUGH ONE COORDINATE, FROM A BOUND OF THE MAYER WEIGHTS.**
    Numbers `ε p ≥ 0` with `|mayerWt ν w Q| ≤ ∏ p ∈ Q, ε p` for every `Q`, `lam ≥ 1`,
    `am ≥ 0` and `∑ p ∋ c, ε p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every
    coordinate `c`. -/
theorem sum_abs_activity_mayerWt_le_of_bound (ν : Measure E) {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h2 : ∀ p, 2 ≤ (supp p).card) {ε : P → ℝ} (hε0 : ∀ p, 0 ≤ ε p)
    (hQ : ∀ Q : Finset P, |mayerWt ν w Q| ≤ prodWt ε Q)
    {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (lam * Real.exp am * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am) (b : ι) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) *
        Real.exp (am * (X.card : ℝ)) ≤ am := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hl
  have hΩ : 1 ≤ lam * Real.exp am := by
    have h1 : (1 : ℝ) ≤ Real.exp am := Real.one_le_exp ham
    nlinarith
  have hκ0 : 0 ≤ lam * am := mul_nonneg hlam0.le ham
  have hmain := sum_activity_prodWt_mul_pow_le h2 hε0 hΩ hκ0 hκ b
  have hterm : ∀ X ∈ (Finset.univ : Finset (Finset ι)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ)) ≤
        lam⁻¹ * (activity supp (prodWt ε) X * (lam * Real.exp am) ^ X.card) := by
    intro X hX
    have hc : 2 ≤ X.card := (Finset.mem_filter.mp hX).2.1
    have hlampow : lam ^ X.card = lam * lam ^ (X.card - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpow : (lam * Real.exp am) ^ X.card =
        lam * (lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm (X.card : ℝ) am, hlampow]
      ring
    rw [hpow]
    have habs := abs_activity_mayerWt_le_of_bound (supp := supp) ν hQ X
    have hnn : 0 ≤ lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ)) :=
      mul_nonneg (pow_nonneg hlam0.le _) (Real.exp_pos _).le
    calc |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))
        = |activity supp (mayerWt ν w) X| *
            (lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))) := by ring
      _ ≤ activity supp (prodWt ε) X *
            (lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))) :=
          mul_le_mul_of_nonneg_right habs hnn
      _ = lam⁻¹ * (activity supp (prodWt ε) X *
            (lam * (lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))))) := by
          field_simp
  calc ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))
      ≤ ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
          lam⁻¹ * (activity supp (prodWt ε) X * (lam * Real.exp am) ^ X.card) :=
        Finset.sum_le_sum hterm
    _ = lam⁻¹ * ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter
          (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
          activity supp (prodWt ε) X * (lam * Real.exp am) ^ X.card :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ lam⁻¹ * (lam * am) := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hlam0.le)
    _ = am := by field_simp

omit [DecidableEq P] in
/-- **THE TAILS OF THE CONNECTED COEFFICIENTS, FROM A BOUND OF THE MAYER WEIGHTS.** Under the
    same hypotheses, for local weights with supports of at least two coordinates, the sum of
    `|conn (setZ ν supp w) X|` over the sets of at least `n` coordinates through `b` is at
    most `lam am / lam ^ n`. -/
theorem sum_abs_conn_setZ_card_ge_le_of_bound (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (h2 : ∀ p, 2 ≤ (supp p).card) {ε : P → ℝ} (hε0 : ∀ p, 0 ≤ ε p)
    (hQ : ∀ Q : Finset P, |mayerWt ν w Q| ≤ ∏ p ∈ Q, ε p)
    {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (lam * Real.exp am * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am)
    (b : ι) (n : ℕ) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ b ∈ X ∧ n ≤ X.card),
      |conn (setZ ν supp w) X| ≤ lam * am / lam ^ n := by
  classical
  have htail := sum_abs_conn_card_ge_le (ζ := setZ ν supp w)
    (K := activity supp (mayerWt ν w)) hl ham (h.setZ_empty ν)
    (fun T b _ ↦ setZ_rec ν h h2 T b)
    (sum_abs_activity_mayerWt_le_of_bound ν h2 hε0 (fun Q ↦ hQ Q) hl ham hκ)
    (S := Finset.univ) (Finset.mem_univ b) n
  rwa [Finset.powerset_univ] at htail

end Bound

/-! ## Section 2. The Mayer weights in mean powers -/

section MeanPow

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]
  {P : Type*} [Fintype P]

/-- The `m`-th root of the integral of `|w p - 1| ^ m`. -/
def meanPow (ν : Measure E) (w : P → (ι → E) → ℝ) (m : ℕ) (p : P) : ℝ :=
  (∫ U, |w p U - 1| ^ m ∂(Measure.pi fun _ : ι ↦ ν)) ^ ((1 : ℝ) / m)

omit [DecidableEq ι] [Fintype P] in
theorem meanPow_nonneg (ν : Measure E) (w : P → (ι → E) → ℝ) (m : ℕ) (p : P) :
    0 ≤ meanPow ν w m p :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m) _

omit [DecidableEq ι] [Fintype P] in
theorem integrable_abs_sub_one_pow (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (m : ℕ) (p : P) :
    Integrable (fun U : ι → E ↦ |w p U - 1| ^ m) (Measure.pi fun _ : ι ↦ ν) := by
  obtain ⟨B, hB⟩ := h.bdd p
  refine Integrable.mono' (integrable_const ((|B| + 1) ^ m))
    ((continuous_abs.measurable.comp ((h.meas p).sub_const 1)).pow_const m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
  rw [abs_le]
  constructor
  · linarith [h.pos p U, abs_nonneg B]
  · linarith [hB U, le_abs_self B]

/-- **THE MAYER WEIGHT IN MEAN POWERS.** When every coordinate lies in at most `m` supports,
    `m > 0`, the Mayer weight of every set `Q` of plaquettes is at most the product over `Q` of
    the `m`-th roots of the integrals of `|w p - 1| ^ m`, in absolute value. -/
theorem abs_mayerWt_le_prod_meanPow (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) {m : ℕ}
    (hm : 0 < m) (hcov : ∀ i : ι, (Finset.univ.filter (fun p ↦ i ∈ supp p)).card ≤ m)
    (Q : Finset P) : |mayerWt ν w Q| ≤ ∏ p ∈ Q, meanPow ν w m p := by
  unfold mayerWt meanPow
  refine abs_integral_prod_le ν Q supp (f := fun p U ↦ w p U - 1)
    (fun p _ ↦ (h.meas p).sub_const 1)
    (fun p _ x y hxy ↦ congrArg (· - 1) (h.dep p x y hxy)) hm (fun i ↦ ?_)
    (fun p _ ↦ integrable_abs_sub_one_pow ν h m p)
  exact (Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.subset_univ Q))).trans (hcov i)

/-- **THE TAILS OF THE CONNECTED COEFFICIENTS OF LOCAL WEIGHTS NEAR ONE IN MEAN POWER.**
    Supports of at least two coordinates, every coordinate in at most `m` supports, `m > 0`,
    `lam ≥ 1`, `am ≥ 0` and
    `∑ p ∋ c, meanPow ν w m p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every
    coordinate `c`: the sum of `|conn (setZ ν supp w) X|` over the sets of at least `n`
    coordinates through `b` is at most `lam am / lam ^ n`. -/
theorem sum_abs_conn_setZ_card_ge_le_of_meanPow (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (h2 : ∀ p, 2 ≤ (supp p).card) {m : ℕ} (hm : 0 < m)
    (hcov : ∀ i : ι, (Finset.univ.filter (fun p ↦ i ∈ supp p)).card ≤ m)
    {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      meanPow ν w m p * (lam * Real.exp am * Real.exp (lam * am)) ^ (supp p).card ≤
        lam * am)
    (b : ι) (n : ℕ) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ b ∈ X ∧ n ≤ X.card),
      |conn (setZ ν supp w) X| ≤ lam * am / lam ^ n :=
  sum_abs_conn_setZ_card_ge_le_of_bound ν h h2 (meanPow_nonneg ν w m)
    (abs_mayerWt_le_prod_meanPow ν h hm hcov) hl ham hκ b n

end MeanPow

/-! ## Section 3. Local weights near one in mean power on a double cover with slabs -/

section Cover

variable {E : Type*} [MeasurableSpace E] {ιh ιf : Type*} {Ph Pf : Type*}
  [Fintype ιh] [DecidableEq ιh] [Fintype ιf] [DecidableEq ιf] [Fintype Ph] [Fintype Pf]

/-- **LOCAL WEIGHTS NEAR ONE IN MEAN POWER ON A DOUBLE COVER WITH `n` SLABS AGAINST TWICE THE
    BASE.** Weights of the cover and of the base that correspond, supports of at least two
    coordinates in equal or neighbouring slabs, every coordinate in at most `m` supports, and
    `∑ p ∋ c, meanPow ν w m p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate
    of the cover and of the base. -/
theorem abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_meanPow
    (ν : Measure E) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {π : ιf → ιh} {τ : ιf → ιf} {σb : ιh → ZMod n} {σ : ιf → ZMod (2 * n)}
    (hcov : SlabCover n π τ σb σ)
    {supph : Ph → Finset ιh} {suppf : Pf → Finset ιf} {πP : Pf → Ph} {τP : Pf → Pf}
    (hP : PlaqCover π τ supph suppf πP τP)
    {wh : Ph → (ιh → E) → ℝ} {wf : Pf → (ιf → E) → ℝ}
    (hLh : LocalWeights supph wh) (hLf : LocalWeights suppf wf)
    (hw : ∀ (p : Pf) (U : ιf → E) (V : ιh → E), (∀ i ∈ suppf p, V (π i) = U i) →
      wf p U = wh (πP p) V)
    (hnear : ∀ p, ∀ a ∈ suppf p, ∀ b ∈ suppf p, Near (2 * n) (σ a) (σ b))
    (h2h : ∀ q, 2 ≤ (supph q).card) (h2f : ∀ p, 2 ≤ (suppf p).card)
    {m : ℕ} (hm : 0 < m)
    (hmh : ∀ i : ιh, (Finset.univ.filter (fun q ↦ i ∈ supph q)).card ≤ m)
    (hmf : ∀ i : ιf, (Finset.univ.filter (fun p ↦ i ∈ suppf p)).card ≤ m)
    {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hκh : ∀ c : ιh, ∑ q ∈ Finset.univ.filter (fun q ↦ c ∈ supph q),
      meanPow ν wh m q * (lam * Real.exp am * Real.exp (lam * am)) ^ (supph q).card ≤
        lam * am)
    (hκf : ∀ c : ιf, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ suppf p),
      meanPow ν wf m p * (lam * Real.exp am * Real.exp (lam * am)) ^ (suppf p).card ≤
        lam * am) :
    |Real.log (∫ U, ∏ p, wf p U ∂(Measure.pi fun _ : ιf ↦ ν)) -
        2 * Real.log (∫ V, ∏ q, wh q V ∂(Measure.pi fun _ : ιh ↦ ν))| ≤
      (Fintype.card ιf : ℝ) * (lam * am / lam ^ n) +
        2 * ((Fintype.card ιh : ℝ) * (lam * am / lam ^ n)) :=
  abs_log_integral_cover_sub_two_mul_log_integral_base_le ν hn hcov hP hLh hLf hw hnear
    (fun b ↦ sum_abs_conn_setZ_card_ge_le_of_meanPow ν hLh h2h hm hmh hl ham hκh b n)
    (fun b ↦ sum_abs_conn_setZ_card_ge_le_of_meanPow ν hLf h2f hm hmf hl ham hκf b n)

end Cover

end

end Aperanton.MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D
