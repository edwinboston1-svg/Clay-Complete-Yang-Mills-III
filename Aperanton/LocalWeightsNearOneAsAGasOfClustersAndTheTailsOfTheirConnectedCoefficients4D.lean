/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D
import Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D

/-!
# Local weights near one as a gas of clusters, and the tails of their connected coefficients

Namespace
`Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D`.

Local weights `w p` on a product of probability spaces, every support of at least two
coordinates.

* `mayerWt ν w Q`: the integral of the product of `w p - 1` over the plaquettes of `Q`;
  `mayerWt_union`: it is a product over two sets of plaquettes with disjoint supports.
* `setZ_eq_total`: the total of `T` is the sum of `mayerWt` over the sets of plaquettes
  inside `T`.
* `setZ_rec`: `setZ T = setZ (T.erase b) + ∑ X ⊆ T, b ∈ X, 2 ≤ |X|, K X * setZ (T \ X)` with
  `K X = activity supp (mayerWt ν w) X`, the sum of `mayerWt` over the clusters of plaquettes
  whose supports have the union `X`; `setZ_eq_hcZ`: the totals are the gas of clusters with
  the activities `K`.
* `abs_activity_mayerWt_le`: for `|w p U - 1| ≤ ε p`, `|K X|` is at most the activity of `X`
  for the products of the numbers `ε p`.
* `sum_abs_conn_setZ_card_ge_le`: for `lam ≥ 1`, `am ≥ 0` and
  `∑ p ∋ c, ε p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate `c`, the
  sum of `|conn (setZ ν supp w) X|` over the sets of at least `n` coordinates through one
  coordinate is at most `lam am / lam ^ n`.
* `abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_near_one`: for such weights on a
  double cover with `n` slabs and on its base,
  `|log ∫ ∏ wf - 2 log ∫ ∏ wh| ≤ (|ιf| + 2 |ιh|) lam am / lam ^ n`.
-/

set_option autoImplicit false

namespace Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D

open MeasureTheory
open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
open Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D
open Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D

noncomputable section

/-! ## Section 1. The integral of a bounded function against a probability measure -/

section Bound

/-- The integral of an integrable function of absolute value at most `c` against a probability
    measure has absolute value at most `c`. -/
theorem abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Integrable F μ) {c : ℝ}
    (hc : ∀ a, |F a| ≤ c) : |∫ a, F a ∂μ| ≤ c := by
  have h1 : ∫ a, F a ∂μ ≤ ∫ _, c ∂μ :=
    integral_mono hF (integrable_const c) fun a ↦ (abs_le.mp (hc a)).2
  have h2 : ∫ _, -c ∂μ ≤ ∫ a, F a ∂μ :=
    integral_mono (integrable_const (-c)) hF fun a ↦ (abs_le.mp (hc a)).1
  rw [integral_const, probReal_univ, one_smul] at h1 h2
  exact abs_le.mpr ⟨h2, h1⟩

end Bound

/-! ## Section 2. The Mayer weight of a set of plaquettes and the recursion of the totals -/

section Mayer

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- The integral of the product of `w p - 1` over the plaquettes of `Q`. -/
def mayerWt (ν : Measure E) (w : P → (ι → E) → ℝ) (Q : Finset P) : ℝ :=
  ∫ U, ∏ p ∈ Q, (w p U - 1) ∂(Measure.pi fun _ : ι ↦ ν)

omit [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] in
theorem measurable_prod_sub_one {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) (Q : Finset P) :
    Measurable fun U : ι → E ↦ ∏ p ∈ Q, (w p U - 1) :=
  Finset.measurable_prod Q fun p _ ↦ (h.meas p).sub_const 1

omit [Fintype ι] [Fintype P] [DecidableEq P] in
theorem prod_sub_one_dep {supp : P → Finset ι} {w : P → (ι → E) → ℝ}
    (h : LocalWeights supp w) (Q : Finset P) (U U' : ι → E)
    (hU : ∀ i ∈ unionSupp supp Q, U i = U' i) :
    ∏ p ∈ Q, (w p U - 1) = ∏ p ∈ Q, (w p U' - 1) :=
  Finset.prod_congr rfl fun p hp ↦ by
    rw [h.dep p U U' fun i hi ↦ hU i (subset_unionSupp hp hi)]

omit [DecidableEq ι] [Fintype P] [DecidableEq P] in
theorem integrable_prod_sub_one (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (Q : Finset P) :
    Integrable (fun U : ι → E ↦ ∏ p ∈ Q, (w p U - 1)) (Measure.pi fun _ : ι ↦ ν) := by
  choose B hB using h.bdd
  refine Integrable.mono' (integrable_const (∏ p ∈ Q, (|B p| + 1)))
    (measurable_prod_sub_one h Q).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _) fun p _ ↦ ?_
  rw [abs_le]
  constructor
  · linarith [h.pos p U, abs_nonneg (B p)]
  · linarith [hB p U, le_abs_self (B p)]

omit [Fintype P] in
/-- **The Mayer weight is a product over two sets of plaquettes with disjoint supports.** -/
theorem mayerWt_union (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (C Q' : Finset P)
    (hd : Disjoint (unionSupp supp C) (unionSupp supp Q')) :
    mayerWt ν w (C ∪ Q') = mayerWt ν w C * mayerWt ν w Q' := by
  have hCQ : Disjoint C Q' := by
    rw [Finset.disjoint_left]
    intro p hpC hpQ
    obtain ⟨i, hi⟩ := h.nonempty p
    exact Finset.disjoint_left.mp hd (subset_unionSupp hpC hi) (subset_unionSupp hpQ hi)
  unfold mayerWt
  rw [show (fun U : ι → E ↦ ∏ p ∈ C ∪ Q', (w p U - 1)) =
    fun U ↦ (∏ p ∈ C, (w p U - 1)) * ∏ p ∈ Q', (w p U - 1) from
    funext fun U ↦ Finset.prod_union hCQ]
  exact integral_mul_of_disjoint ν hd (measurable_prod_sub_one h C)
    (measurable_prod_sub_one h Q') (prod_sub_one_dep h C) (prod_sub_one_dep h Q')

omit [DecidableEq P] in
/-- **The total of `T` is the sum of the Mayer weights of the sets of plaquettes inside `T`.** -/
theorem setZ_eq_total (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (T : Finset ι) :
    setZ ν supp w T = total supp (mayerWt ν w) T := by
  unfold setZ total mayerWt
  have hexp : (fun U : ι → E ↦ weightIn supp w T U) =
      fun U ↦ ∑ Q ∈ (plaqIn supp T).powerset, ∏ p ∈ Q, (w p U - 1) := by
    funext U
    calc weightIn supp w T U = ∏ p ∈ plaqIn supp T, (1 + (w p U - 1)) := by
          unfold weightIn plaqIn
          exact Finset.prod_congr rfl fun p _ ↦ by ring
      _ = ∑ Q ∈ (plaqIn supp T).powerset, ∏ p ∈ Q, (w p U - 1) := Finset.prod_one_add _
  rw [hexp, integral_finsetSum]
  intro Q _
  exact integrable_prod_sub_one ν h Q

/-- **THE RECURSION OF THE TOTALS OF LOCAL WEIGHTS.** For supports of at least two coordinates
    and every `b`: the total of `T` is the total of `T` without `b` plus the sum, over the sets
    `X ⊆ T` of at least two coordinates through `b`, of the activity of `X` times the total of
    `T \ X`. -/
theorem setZ_rec (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (h2 : ∀ p, 2 ≤ (supp p).card)
    (T : Finset ι) (b : ι) :
    setZ ν supp w T = setZ ν supp w (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        activity supp (mayerWt ν w) X * setZ ν supp w (T \ X) := by
  rw [setZ_eq_total ν h T, setZ_eq_total ν h (T.erase b),
    total_rec h2 (mayerWt_union ν h) T b]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun X _ ↦ ?_)
  rw [setZ_eq_total ν h (T \ X)]

/-- **The totals of local weights are a gas of clusters.** -/
theorem setZ_eq_hcZ (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) (h2 : ∀ p, 2 ≤ (supp p).card)
    (T : Finset ι) : setZ ν supp w T = hcZ (activity supp (mayerWt ν w)) T :=
  eq_hcZ_of_rec (h.setZ_empty ν) (fun T b _ ↦ setZ_rec ν h h2 T b) T

omit [DecidableEq ι] [Fintype P] [DecidableEq P] in
theorem abs_mayerWt_le (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) {ε : P → ℝ}
    (hε : ∀ p U, |w p U - 1| ≤ ε p) (Q : Finset P) : |mayerWt ν w Q| ≤ prodWt ε Q := by
  unfold mayerWt prodWt
  refine abs_integral_le_of_abs_le _ (integrable_prod_sub_one ν h Q) fun U ↦ ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _) fun p _ ↦ hε p U

/-- **The activities are bounded by the activities of the bounds of the weights.** -/
theorem abs_activity_mayerWt_le (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w) {ε : P → ℝ}
    (hε : ∀ p U, |w p U - 1| ≤ ε p) (X : Finset ι) :
    |activity supp (mayerWt ν w) X| ≤ activity supp (prodWt ε) X := by
  unfold activity
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun C _ ↦ abs_mayerWt_le ν h hε C)

/-- **THE SUM OF THE ACTIVITIES OF LOCAL WEIGHTS NEAR ONE THROUGH ONE COORDINATE.** For
    `|w p U - 1| ≤ ε p`, `lam ≥ 1`, `am ≥ 0` and
    `∑ p ∋ c, ε p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate `c`. -/
theorem sum_abs_activity_mayerWt_le (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (h2 : ∀ p, 2 ≤ (supp p).card) {ε : P → ℝ} (hε : ∀ p U, |w p U - 1| ≤ ε p)
    {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hκ : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (lam * Real.exp am * Real.exp (lam * am)) ^ (supp p).card ≤ lam * am) (b : ι) :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      |activity supp (mayerWt ν w) X| * lam ^ (X.card - 1) *
        Real.exp (am * (X.card : ℝ)) ≤ am := by
  obtain ⟨e₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hε0 : ∀ p, 0 ≤ ε p := fun p ↦ (abs_nonneg _).trans (hε p fun _ ↦ e₀)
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
    have habs := abs_activity_mayerWt_le ν h hε X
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
/-- **THE TAILS OF THE CONNECTED COEFFICIENTS OF LOCAL WEIGHTS NEAR ONE.** Under the same
    hypotheses, the sum of `|conn (setZ ν supp w) X|` over the sets of at least `n` coordinates
    through `b` is at most `lam am / lam ^ n`. -/
theorem sum_abs_conn_setZ_card_ge_le (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {w : P → (ι → E) → ℝ} (h : LocalWeights supp w)
    (h2 : ∀ p, 2 ≤ (supp p).card) {ε : P → ℝ} (hε : ∀ p U, |w p U - 1| ≤ ε p)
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
    (sum_abs_activity_mayerWt_le ν h h2 hε hl ham hκ)
    (S := Finset.univ) (Finset.mem_univ b) n
  rwa [Finset.powerset_univ] at htail

end Mayer

/-! ## Section 3. Local weights near one on a double cover with slabs -/

section Cover

variable {E : Type*} [MeasurableSpace E] {ιh ιf : Type*} {Ph Pf : Type*}
  [Fintype ιh] [DecidableEq ιh] [Fintype ιf] [DecidableEq ιf]
  [Fintype Ph] [Fintype Pf]

/-- **LOCAL WEIGHTS NEAR ONE ON A DOUBLE COVER WITH `n` SLABS AGAINST TWICE THE BASE.** For
    weights of the cover and of the base that correspond, supports of at least two coordinates
    in equal or neighbouring slabs, `|w - 1| ≤ ε`, `lam ≥ 1`, `am ≥ 0` and
    `∑ p ∋ c, ε p (lam exp am exp (lam am)) ^ |supp p| ≤ lam am` at every coordinate of the
    cover and of the base. -/
theorem abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_near_one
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
    {εh : Ph → ℝ} {εf : Pf → ℝ} (hεh : ∀ q V, |wh q V - 1| ≤ εh q)
    (hεf : ∀ p U, |wf p U - 1| ≤ εf p) {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hκh : ∀ c : ιh, ∑ q ∈ Finset.univ.filter (fun q ↦ c ∈ supph q),
      εh q * (lam * Real.exp am * Real.exp (lam * am)) ^ (supph q).card ≤ lam * am)
    (hκf : ∀ c : ιf, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ suppf p),
      εf p * (lam * Real.exp am * Real.exp (lam * am)) ^ (suppf p).card ≤ lam * am) :
    |Real.log (∫ U, ∏ p, wf p U ∂(Measure.pi fun _ : ιf ↦ ν)) -
        2 * Real.log (∫ V, ∏ q, wh q V ∂(Measure.pi fun _ : ιh ↦ ν))| ≤
      (Fintype.card ιf : ℝ) * (lam * am / lam ^ n) +
        2 * ((Fintype.card ιh : ℝ) * (lam * am / lam ^ n)) :=
  abs_log_integral_cover_sub_two_mul_log_integral_base_le ν hn hcov hP hLh hLf hw hnear
    (fun b ↦ sum_abs_conn_setZ_card_ge_le ν hLh h2h hεh hl ham hκh b n)
    (fun b ↦ sum_abs_conn_setZ_card_ge_le ν hLf h2f hεf hl ham hκf b n)

end Cover

end

end Aperanton.LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D
