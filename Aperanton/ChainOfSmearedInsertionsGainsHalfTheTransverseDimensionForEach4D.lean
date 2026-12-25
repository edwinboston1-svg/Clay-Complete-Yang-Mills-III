/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# A chain of smeared insertions gains half the transverse dimension for each

Namespace `Aperanton.ChainOfSmearedInsertions4D`.

A chain of `N` places stands at distances of at least `2 q` from one to the next; at every place a
point is drawn in a transverse space `Y` of the dimension `d` from a law of bounded density, all of
them independent; further points, the ends, stand at a distance from the chain that grows by `2 q`
from place to place. The factor of the point `i` is `1 + A ∑ j ≠ i, (r i j + |y i - y j|) ^ (-s)`,
with `r i j` the distance of the places.

* `lintegral_prod_le_pow`: ONE-SIDED PRODUCTS: factors that do not see the later coordinates, each
  with a mean of at most `I` in its own, have a product with a mean of at most `I ^ n`.
* `lintegral_prod_add_le`: TWO SIDES: factors `a c + b c`, with `a` blind to the later and `b` blind
  to the earlier coordinates, each at most `S` and with a mean of at most `I` in its own: the
  product has a mean of at most `(2 J) ^ n` when `S I ≤ J ^ 2`.
* `lintegral_wt_le`: the mean of `(r + |u - v|) ^ (-s)` over a law of density at most `M` is at most
  a constant times `r ^ (d - s)`.
* `chain_bound`: THE STATEMENT: for `d + 1 < s` the mean of the product of the factors of all the
  points, the ends among them, is at most `endC * (rate (1 + q ^ (-(s - d / 2)))) ^ N`, for every
  number `N` of places in the chain; `rate` depends on `A`, `s`, `d` and the bound `M` of the
  density alone, and `endC` does not depend on `N`.
* `abs_integral_le_of_chain`: the same for the mean of a function that is bounded by a constant
  times the product of the factors.

FROM WHICH HYPOTHESES: `d + 1 < s`, a density of at most `M` at the places of the chain, any laws at
the ends, and the distances.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `endC` holds the number of the ends, their distance
from the chain, their distances from one another and `q`, and not `N`. For `d = 2` and `s = 4` the
cost of an insertion is `q ^ (-3)`.

THE ROW: a point with no smearing costs `q ^ (-s)`; with the smearing two neighbours come close only
together, so the gain `q ^ d` is one for two points.

THE CONTROLS: with no smearing the law is a point mass, which has no bounded density, and the cost
is `q ^ (-s)`; the sums over the chain are finite only for `d + 1 < s`, which is used there.

THE FIELD IT WORKS TOWARDS: the field `chain` of `OneMirror` in the module
`TurnsOfAFunctionOfLabelledPlacesOfThePlaneWithTwoMirrors4D`, with `κ = s - 1 < 4` for `s < 5`, and
with it the invariance of the limits of the correlators under `O(4)`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace Aperanton.ChainOfSmearedInsertions4D

noncomputable section

/-! ## 1. Products of one-sided factors over a product of probability spaces -/

section OneSided

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Y : Type*} [MeasurableSpace Y]
  (ν : κ → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]

/-- One coordinate may be drawn again. -/
lemma lintegral_update {F : (κ → Y) → ℝ≥0∞} (hF : Measurable F) (i : κ) :
    ∫⁻ y, F y ∂(Measure.pi ν)
      = ∫⁻ y, ∫⁻ u, F (Function.update y i u) ∂(ν i) ∂(Measure.pi ν) := by
  have e : (fun y ↦ ∫⁻ u, F (Function.update y i u) ∂(ν i)) = lmarginal ν {i} F :=
    (lmarginal_singleton F i).symm
  have hG : Measurable fun y ↦ ∫⁻ u, F (Function.update y i u) ∂(ν i) := by
    rw [e]
    exact hF.lmarginal ν
  refine lintegral_eq_of_lmarginal_eq {i} hF hG ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext y
  simp only [Function.update_idem]
  rw [lintegral_const, measure_univ, mul_one]

/-- **ONE-SIDED PRODUCTS**: factors that do not see the later coordinates, each with a mean of at
    most `I` in its own coordinate, have a product with a mean of at most `I ^ n`. -/
theorem lintegral_prod_le_pow {τ : κ → ℝ} {a : κ → (κ → Y) → ℝ≥0∞} (ha : ∀ c, Measurable (a c))
    {I : ℝ≥0∞} (t : Finset κ) (hτ : Set.InjOn τ t)
    (hdep : ∀ c ∈ t, ∀ e ∈ t, τ c < τ e →
      ∀ (y : κ → Y) (u : Y), a c (Function.update y e u) = a c y)
    (hI : ∀ c ∈ t, ∀ y : κ → Y, ∫⁻ u, a c (Function.update y c u) ∂(ν c) ≤ I) :
    ∫⁻ y, ∏ c ∈ t, a c y ∂(Measure.pi ν) ≤ I ^ t.card := by
  have main : ∀ r : Finset κ, r ⊆ t →
      ∫⁻ y, ∏ c ∈ r, a c y ∂(Measure.pi ν) ≤ I ^ r.card := by
    intro r
    refine Finset.induction_on_max_value τ r (fun _ ↦ by simp) fun e s hes hmax ih hst ↦ ?_
    have het : e ∈ t := hst (mem_insert_self e s)
    have hs : s ⊆ t := fun c hc ↦ hst (mem_insert_of_mem hc)
    have hm : Measurable fun y ↦ ∏ c ∈ insert e s, a c y :=
      Finset.measurable_fun_prod _ fun c _ ↦ ha c
    have hms : Measurable fun y ↦ ∏ c ∈ s, a c y := Finset.measurable_fun_prod _ fun c _ ↦ ha c
    rw [lintegral_update ν hm e, card_insert_of_notMem hes, pow_succ']
    have h1 : ∀ y : κ → Y, ∫⁻ u, ∏ c ∈ insert e s, a c (Function.update y e u) ∂(ν e)
        ≤ I * ∏ c ∈ s, a c y := by
      intro y
      have h2 : ∀ u : Y, ∏ c ∈ insert e s, a c (Function.update y e u)
          = a e (Function.update y e u) * ∏ c ∈ s, a c y := by
        intro u
        rw [prod_insert hes]
        congr 1
        refine prod_congr rfl fun c hc ↦ hdep c (hs hc) e het ?_ y u
        exact lt_of_le_of_ne (hmax c hc) fun h ↦ hes (hτ (hs hc) het h ▸ hc)
      have h3 : Measurable fun u ↦ a e (Function.update y e u) :=
        (ha e).comp (measurable_update y)
      simp_rw [h2]
      rw [lintegral_mul_const _ h3]
      exact mul_le_mul_left (hI e het y) _
    calc ∫⁻ y, ∫⁻ u, ∏ c ∈ insert e s, a c (Function.update y e u) ∂(ν e) ∂(Measure.pi ν)
        ≤ ∫⁻ y, I * ∏ c ∈ s, a c y ∂(Measure.pi ν) := lintegral_mono h1
      _ = I * ∫⁻ y, ∏ c ∈ s, a c y ∂(Measure.pi ν) := lintegral_const_mul _ hms
      _ ≤ I * I ^ s.card := mul_le_mul_right (ih hs) _
  exact main t subset_rfl

/-- **TWO SIDES**: factors `a c + b c`, with `a` blind to the later and `b` blind to the earlier
    coordinates, each at most `S` and with a mean of at most `I` in its own coordinate, have a
    product with a mean of at most `(2 J) ^ n` when `S I ≤ J ^ 2`. -/
theorem lintegral_prod_add_le {τ : κ → ℝ} {a b : κ → (κ → Y) → ℝ≥0∞}
    (ha : ∀ c, Measurable (a c)) (hb : ∀ c, Measurable (b c)) {I S J : ℝ≥0∞} (t : Finset κ)
    (hτ : Set.InjOn τ t)
    (hda : ∀ c ∈ t, ∀ e ∈ t, τ c < τ e →
      ∀ (y : κ → Y) (u : Y), a c (Function.update y e u) = a c y)
    (hdb : ∀ c ∈ t, ∀ e ∈ t, τ e < τ c →
      ∀ (y : κ → Y) (u : Y), b c (Function.update y e u) = b c y)
    (hIa : ∀ c ∈ t, ∀ y : κ → Y, ∫⁻ u, a c (Function.update y c u) ∂(ν c) ≤ I)
    (hIb : ∀ c ∈ t, ∀ y : κ → Y, ∫⁻ u, b c (Function.update y c u) ∂(ν c) ≤ I)
    (hSa : ∀ c ∈ t, ∀ y, a c y ≤ S) (hSb : ∀ c ∈ t, ∀ y, b c y ≤ S) (hJ : S * I ≤ J ^ 2) :
    ∫⁻ y, ∏ c ∈ t, (a c y + b c y) ∂(Measure.pi ν) ≤ (2 * J) ^ t.card := by
  have hma : ∀ r : Finset κ, Measurable fun y ↦ ∏ c ∈ r, a c y := fun r ↦
    Finset.measurable_fun_prod _ fun c _ ↦ ha c
  have hmb : ∀ r : Finset κ, Measurable fun y ↦ ∏ c ∈ r, b c y := fun r ↦
    Finset.measurable_fun_prod _ fun c _ ↦ hb c
  have hτ' : Set.InjOn (fun c ↦ -τ c) t := fun c hc e he h ↦ hτ hc he (neg_injective h)
  have hmt : ∀ r : Finset κ,
      Measurable fun y ↦ (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y := fun r ↦
    (hma r).mul (hmb _)
  -- one term of the expansion
  have term : ∀ r ∈ t.powerset,
      ∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν) ≤ J ^ t.card := by
    intro r hr
    have hrt : r ⊆ t := mem_powerset.mp hr
    have hst : t \ r ⊆ t := sdiff_subset
    have hcard : (t \ r).card + r.card = t.card := by
      rw [card_sdiff_of_subset hrt]
      exact Nat.sub_add_cancel (card_le_card hrt)
    have x1 : ∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν)
        ≤ I ^ r.card * S ^ (t \ r).card := by
      calc ∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν)
          ≤ ∫⁻ y, (∏ c ∈ r, a c y) * S ^ (t \ r).card ∂(Measure.pi ν) :=
            lintegral_mono fun y ↦ mul_le_mul_right
              (prod_le_pow_card _ _ _ fun c hc ↦ hSb c (hst hc) y) _
        _ = (∫⁻ y, ∏ c ∈ r, a c y ∂(Measure.pi ν)) * S ^ (t \ r).card :=
            lintegral_mul_const _ (hma r)
        _ ≤ _ := mul_le_mul_left (lintegral_prod_le_pow ν ha r (hτ.mono hrt)
            (fun c hc e he ↦ hda c (hrt hc) e (hrt he)) fun c hc ↦ hIa c (hrt hc)) _
    have x2 : ∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν)
        ≤ S ^ r.card * I ^ (t \ r).card := by
      calc ∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν)
          ≤ ∫⁻ y, S ^ r.card * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν) :=
            lintegral_mono fun y ↦ mul_le_mul_left
              (prod_le_pow_card _ _ _ fun c hc ↦ hSa c (hrt hc) y) _
        _ = S ^ r.card * ∫⁻ y, ∏ c ∈ t \ r, b c y ∂(Measure.pi ν) :=
            lintegral_const_mul _ (hmb _)
        _ ≤ _ := mul_le_mul_right (lintegral_prod_le_pow ν (τ := fun c ↦ -τ c) hb (t \ r)
            (hτ'.mono hst) (fun c hc e he h ↦ hdb c (hst hc) e (hst he) (neg_lt_neg_iff.mp h))
            fun c hc ↦ hIb c (hst hc)) _
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    calc (∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν)) ^ 2
        ≤ (I ^ r.card * S ^ (t \ r).card) * (S ^ r.card * I ^ (t \ r).card) := by
          rw [sq]
          exact mul_le_mul' x1 x2
      _ = (S * I) ^ t.card := by
          rw [← hcard, pow_add, mul_pow, mul_pow]
          ring
      _ ≤ (J ^ 2) ^ t.card := pow_le_pow_left' hJ _
      _ = (J ^ t.card) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [prod_add]
  rw [lintegral_finsetSum t.powerset fun r _ ↦ hmt r]
  calc ∑ r ∈ t.powerset, ∫⁻ y, (∏ c ∈ r, a c y) * ∏ c ∈ t \ r, b c y ∂(Measure.pi ν)
      ≤ ∑ _r ∈ t.powerset, J ^ t.card := sum_le_sum term
    _ = (2 * J) ^ t.card := by
        rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow]
        push_cast
        rfl

end OneSided

/-! ## 2. The mean of one weight -/

/-- the weight of two points at the distance `r` along the plane and `v` across it -/
def wt {Y : Type*} [Norm Y] (s r : ℝ) (v : Y) : ℝ := (r + ‖v‖) ^ (-s)

section Norm

variable {Y : Type*} [SeminormedAddCommGroup Y]

lemma wt_nonneg {s r : ℝ} (hr : 0 ≤ r) (v : Y) : 0 ≤ wt s r v :=
  Real.rpow_nonneg (add_nonneg hr (norm_nonneg v)) _

lemma wt_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (v : Y) : wt s r v ≤ r ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos hr (le_add_of_nonneg_right (norm_nonneg v)) (neg_nonpos.mpr hs)

lemma measurable_wt [MeasurableSpace Y] [OpensMeasurableSpace Y] (s r : ℝ) :
    Measurable (wt s r : Y → ℝ) := by
  unfold wt
  fun_prop

end Norm

/-- the integral of the weight at the distance `1` -/
def wtc {Y : Type*} [Norm Y] [MeasurableSpace Y] (μ : Measure Y) (s : ℝ) : ℝ :=
  ∫ v : Y, (1 + ‖v‖) ^ (-s) ∂μ

lemma wtc_nonneg {Y : Type*} [SeminormedAddCommGroup Y] [MeasurableSpace Y] (μ : Measure Y)
    (s : ℝ) : 0 ≤ wtc μ s :=
  integral_nonneg fun v ↦ Real.rpow_nonneg (by positivity) _

section Weight

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]

lemma integral_wt {s : ℝ} (hs : (Module.finrank ℝ Y : ℝ) < s) {r : ℝ} (hr : 0 < r) :
    Integrable (wt s r) μ ∧ ∫ v, wt s r v ∂μ = wtc μ s * r ^ ((Module.finrank ℝ Y : ℝ) - s) := by
  have e : ∀ v : Y, wt s r (r • v) = r ^ (-s) * (1 + ‖v‖) ^ (-s) := by
    intro v
    unfold wt
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← Real.mul_rpow hr.le (by positivity)]
    congr 1
    ring
  have h1 : Integrable (fun v ↦ wt s r (r • v)) μ := by
    simp_rw [e]
    exact (integrable_one_add_norm hs).const_mul _
  refine ⟨(integrable_comp_smul_iff μ (wt s r) hr.ne').mp h1, ?_⟩
  have h2 := Measure.integral_comp_smul μ (wt s r : Y → ℝ) r
  simp_rw [e] at h2
  have h3 : 0 < r ^ Module.finrank ℝ Y := pow_pos hr _
  rw [integral_const_mul, abs_of_pos (inv_pos.mpr h3), smul_eq_mul] at h2
  have h4 : ∫ v, wt s r v ∂μ = r ^ Module.finrank ℝ Y * (r ^ (-s) * wtc μ s) := by
    unfold wtc
    rw [h2, mul_inv_cancel_left₀ h3.ne']
  rw [h4, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_natCast]
  ring

/-- The mean of a weight over a law of density at most `M`. -/
lemma lintegral_wt_le {ν : Measure Y} {M : ℝ≥0∞} (hν : ν ≤ M • μ) {s : ℝ}
    (hs : (Module.finrank ℝ Y : ℝ) < s) {r : ℝ} (hr : 0 < r) (v₀ : Y) :
    ∫⁻ u, ENNReal.ofReal (wt s r (u - v₀)) ∂ν
      ≤ M * ENNReal.ofReal (wtc μ s * r ^ ((Module.finrank ℝ Y : ℝ) - s)) := by
  calc ∫⁻ u, ENNReal.ofReal (wt s r (u - v₀)) ∂ν
      ≤ ∫⁻ u, ENNReal.ofReal (wt s r (u - v₀)) ∂(M • μ) := lintegral_mono' hν le_rfl
    _ = M * ∫⁻ u, ENNReal.ofReal (wt s r (u - v₀)) ∂μ := lintegral_smul_measure _ _
    _ = M * ∫⁻ u, ENNReal.ofReal (wt s r u) ∂μ := by
        rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (wt s r u)) v₀]
    _ = _ := by
        rw [← (integral_wt μ hs hr).2, ofReal_integral_eq_lintegral_ofReal (integral_wt μ hs hr).1
          (Eventually.of_forall fun v ↦ wt_nonneg hr.le v)]

end Weight

/-! ## 3. Sums along the chain -/

section Sums

/-- the sum of the inverse powers of the numbers `δ, δ + 2 q, δ + 4 q, …` -/
def zet (δ q p : ℝ) : ℝ := ∑' m : ℕ, (δ + 2 * q * m) ^ (-p)

lemma summable_zet {δ q p : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hp : 1 < p) :
    Summable fun m : ℕ ↦ (δ + 2 * q * m) ^ (-p) := by
  obtain ⟨c, hc⟩ : ∃ c, c = min δ (2 * q) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact lt_min hδ (by linarith)
  have h1 : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-p) := by
    have h2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-p) := Real.summable_nat_rpow.mpr (by linarith)
    have h3 := (summable_nat_add_iff 1).mpr h2
    refine h3.congr fun m ↦ ?_
    rw [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (by positivity) _) (fun m ↦ ?_)
    (h1.mul_left (c ^ (-p)))
  rw [← Real.mul_rpow hc0.le (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have h4 : c ≤ δ := by rw [hc]; exact min_le_left _ _
  have h5 : c ≤ 2 * q := by rw [hc]; exact min_le_right _ _
  have h6 : c * m ≤ 2 * q * m := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg m)
  linarith

lemma zet_nonneg {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q) (p : ℝ) : 0 ≤ zet δ q p :=
  tsum_nonneg fun m ↦ Real.rpow_nonneg (by positivity) _

/-- Distances that grow by `2 q` from place to place give one bound for all sums. -/
lemma sum_rpow_le_zet {κ : Type*} {δ q p : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hp : 1 < p)
    (A : Finset κ) {σ : κ → ℕ} (hσ : Set.InjOn σ A) {r : κ → ℝ}
    (hr : ∀ j ∈ A, δ + 2 * q * σ j ≤ r j) : ∑ j ∈ A, r j ^ (-p) ≤ zet δ q p := by
  classical
  calc ∑ j ∈ A, r j ^ (-p) ≤ ∑ j ∈ A, (δ + 2 * q * σ j) ^ (-p) :=
        sum_le_sum fun j hj ↦ Real.rpow_le_rpow_of_nonpos (by positivity) (hr j hj) (by linarith)
    _ = ∑ m ∈ A.image σ, (δ + 2 * q * m) ^ (-p) :=
        (sum_image (f := fun m : ℕ ↦ (δ + 2 * q * m) ^ (-p)) hσ).symm
    _ ≤ zet δ q p := (summable_zet hδ hq hp).sum_le_tsum _ fun m _ ↦
        Real.rpow_nonneg (by positivity) _

/-- From the first distance `2 q` on, the sum is a power of `q`. -/
lemma zet_two_mul {q : ℝ} (hq : 0 < q) (p : ℝ) :
    zet (2 * q) q p = 2 ^ (-p) * zet 1 (1 / 2) p * q ^ (-p) := by
  unfold zet
  rw [mul_right_comm, ← Real.mul_rpow two_pos.le hq.le, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  ring

end Sums

/-! ## 4. The chain with its ends -/

section Chain

variable {ι : Type*} {Y : Type*}

/-- one side of a factor: one and the weights to the points of the set `B` -/
def side [SeminormedAddCommGroup Y] (A s : ℝ) (r : ι → ι → ℝ) (B : Finset ι) (i : ι)
    (y : ι → Y) : ℝ≥0∞ :=
  1 + ∑ j ∈ B, ENNReal.ofReal (A * wt s (r i j) (y i - y j))

/-- the factor of the point `i`: one and the weights to all the other points -/
def fac [SeminormedAddCommGroup Y] [Fintype ι] [DecidableEq ι] (A s : ℝ) (r : ι → ι → ℝ)
    (y : ι → Y) (i : ι) : ℝ :=
  1 + A * ∑ j ∈ univ.erase i, wt s (r i j) (y i - y j)

section Sides

variable [SeminormedAddCommGroup Y]

lemma side_eq {A s : ℝ} (hA : 0 ≤ A) {r : ι → ι → ℝ} {B : Finset ι} {i : ι}
    (hr : ∀ j ∈ B, 0 ≤ r i j) (y : ι → Y) :
    side A s r B i y = ENNReal.ofReal (1 + A * ∑ j ∈ B, wt s (r i j) (y i - y j)) := by
  have h : ∀ j ∈ B, 0 ≤ A * wt s (r i j) (y i - y j) := fun j hj ↦
    mul_nonneg hA (wt_nonneg (hr j hj) _)
  unfold side
  rw [← ENNReal.ofReal_sum_of_nonneg h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sum_nonneg h), mul_sum]

lemma side_update [DecidableEq ι] {A s : ℝ} {r : ι → ι → ℝ} {B : Finset ι} {i e : ι}
    (he : e ∉ B) (hei : i ≠ e) (y : ι → Y) (u : Y) :
    side A s r B i (Function.update y e u) = side A s r B i y := by
  unfold side
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hje : j ≠ e := fun h ↦ he (h ▸ hj)
  rw [Function.update_of_ne hei, Function.update_of_ne hje]

lemma side_le {A s q : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (hs : 1 < s) {r : ι → ι → ℝ}
    {B : Finset ι} {i : ι} {σ' : ι → ℕ} (hσ' : Set.InjOn σ' B)
    (hr : ∀ j ∈ B, 2 * q + 2 * q * σ' j ≤ r i j) (y : ι → Y) :
    side A s r B i y ≤ ENNReal.ofReal (1 + A * zet (2 * q) q s) := by
  have hq2 : 0 < 2 * q := by linarith
  have hr0 : ∀ j ∈ B, 0 < r i j := fun j hj ↦ lt_of_lt_of_le (by positivity) (hr j hj)
  rw [side_eq hA fun j hj ↦ (hr0 j hj).le]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hA) _)
  exact (sum_le_sum fun j hj ↦ wt_le (by linarith) (hr0 j hj) _).trans
    (sum_rpow_le_zet hq2 hq hs B hσ' hr)

lemma measurable_side [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (A s : ℝ) (r : ι → ι → ℝ) (B : Finset ι) (i : ι) :
    Measurable (side A s r B i : (ι → Y) → ℝ≥0∞) := by
  unfold side
  refine Measurable.const_add (Finset.measurable_fun_sum _ fun j _ ↦ ?_) _
  exact (((measurable_wt s (r i j)).comp
    ((measurable_pi_apply i).sub (measurable_pi_apply j))).const_mul A).ennreal_ofReal

/-- The other points of a chain point: the earlier ones, the later ones and the ends. -/
lemma sum_erase_split [Fintype ι] [DecidableEq ι] (T : Finset ι) {σ : ι → ℕ}
    (hσ : Set.InjOn σ T) {i : ι} (hi : i ∈ T) (f : ι → ℝ) :
    ∑ j ∈ univ.erase i, f j = ∑ j ∈ T with σ j < σ i, f j + ∑ j ∈ T with σ i < σ j, f j
      + ∑ j ∈ Tᶜ, f j := by
  have h1 : (univ.erase i : Finset ι) = T.erase i ∪ Tᶜ := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
    constructor
    · intro h
      by_cases hj : j ∈ T
      · exact Or.inl ⟨h, hj⟩
      · exact Or.inr hj
    · rintro (h | h)
      · exact h.1
      · exact fun e ↦ h (e ▸ hi)
  have h2 : T.erase i = {j ∈ T | σ j < σ i} ∪ {j ∈ T | σ i < σ j} := by
    ext j
    simp only [mem_erase, mem_union, mem_filter]
    constructor
    · rintro ⟨h, hj⟩
      rcases lt_trichotomy (σ j) (σ i) with h' | h' | h'
      · exact Or.inl ⟨hj, h'⟩
      · exact absurd (hσ hj hi h') h
      · exact Or.inr ⟨hj, h'⟩
    · rintro (⟨hj, h'⟩ | ⟨hj, h'⟩)
      · exact ⟨fun e ↦ by rw [e] at h'; exact lt_irrefl _ h', hj⟩
      · exact ⟨fun e ↦ by rw [e] at h'; exact lt_irrefl _ h', hj⟩
  have d1 : Disjoint (T.erase i) Tᶜ := disjoint_left.mpr fun j hj h ↦
    (mem_compl.mp h) (mem_of_mem_erase hj)
  have d2 : Disjoint {j ∈ T | σ j < σ i} {j ∈ T | σ i < σ j} :=
    disjoint_left.mpr fun j hj h ↦ lt_asymm (mem_filter.mp hj).2 (mem_filter.mp h).2
  rw [h1, sum_union d1, h2, sum_union d2]

end Sides

lemma split_exp {x w z z' : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hz' : 0 ≤ z') (h : z ≤ z') :
    1 + (x + w + z) ≤ (1 + x + (1 + w)) * Real.exp z' := by
  have h2 : (1 + x + (1 + w)) * (z' + 1) ≤ (1 + x + (1 + w)) * Real.exp z' :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp z') (by linarith)
  nlinarith [mul_nonneg hz' (add_nonneg hx hw)]

lemma two_sides_le {c₁ c₂ X X' W : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (hX : 0 ≤ X) (hX' : 0 ≤ X')
    (hW : 0 ≤ W) (hXW : X ≤ 1 + W ^ 2) (hXW' : X' ≤ 1 + W ^ 2) (hp : X * X' = W ^ 2) :
    (1 + c₁ * X) * (1 + c₂ * X') ≤ (2 * √((1 + c₁) * (1 + c₂)) * (1 + W)) ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have a1 : 1 + c₁ * X ≤ (1 + c₁) * (1 + X) := by nlinarith
  have a2 : 1 + c₂ * X' ≤ (1 + c₂) * (1 + X') := by nlinarith
  have a3 : (1 + X) * (1 + X') ≤ 4 * (1 + W) ^ 2 := by nlinarith
  calc (1 + c₁ * X) * (1 + c₂ * X')
      ≤ ((1 + c₁) * (1 + X)) * ((1 + c₂) * (1 + X')) :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
    _ = (1 + c₁) * (1 + c₂) * ((1 + X) * (1 + X')) := by ring
    _ ≤ (1 + c₁) * (1 + c₂) * (4 * (1 + W) ^ 2) := mul_le_mul_of_nonneg_left a3 (by positivity)
    _ = _ := by ring

/-- The three powers of `q`: the largest weight, its mean, and the cost of an insertion. -/
lemma powers {s d q : ℝ} (hq : 0 < q) (hd : 0 ≤ d) (hs : d + 1 < s) :
    q ^ (-s) ≤ 1 + (q ^ (-(s - d / 2))) ^ 2 ∧ q ^ (-(s - d)) ≤ 1 + (q ^ (-(s - d / 2))) ^ 2 ∧
      q ^ (-s) * q ^ (-(s - d)) = (q ^ (-(s - d / 2))) ^ 2 := by
  have e : (q ^ (-(s - d / 2))) ^ 2 = q ^ (-(2 * s - d)) := by
    rw [sq, ← Real.rpow_add hq]
    congr 1
    ring
  rw [e]
  have h : ∀ p : ℝ, 0 ≤ p → p ≤ 2 * s - d → q ^ (-p) ≤ 1 + q ^ (-(2 * s - d)) := by
    intro p h0 hp
    rcases le_total q 1 with h | h
    · have h1 : q ^ (-p) ≤ q ^ (-(2 * s - d)) :=
        Real.rpow_le_rpow_of_exponent_ge hq h (by linarith)
      linarith
    · have h1 : q ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
      have h2 : 0 ≤ q ^ (-(2 * s - d)) := Real.rpow_nonneg hq.le _
      linarith
  refine ⟨h s (by linarith) (by linarith), h (s - d) (by linarith) (by linarith), ?_⟩
  rw [← Real.rpow_add hq]
  congr 1
  ring

/-- the constant of `m` ends at the distance `δ` from the chain and `δ'` from one another -/
def endC (A s q δ δ' : ℝ) (m : ℕ) : ℝ :=
  (1 + A * (zet δ q s + m * δ' ^ (-s))) ^ m * Real.exp (A * (m * zet δ q s))

lemma endC_nonneg {A s q δ δ' : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (hδ : 0 < δ) (hδ' : 0 < δ')
    (m : ℕ) : 0 ≤ endC A s q δ δ' m := by
  have h1 := zet_nonneg hδ hq s
  have h2 : 0 ≤ δ' ^ (-s) := Real.rpow_nonneg hδ'.le _
  unfold endC
  positivity

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ Y] [BorelSpace Y] [μ.IsAddHaarMeasure] in
/-- the rate of an insertion -/
def rate (A s M : ℝ) : ℝ :=
  4 * √((1 + A * (2 ^ (-s) * zet 1 (1 / 2) s))
    * (1 + A * (M * (wtc μ s * (2 ^ (-(s - Module.finrank ℝ Y))
      * zet 1 (1 / 2) (s - Module.finrank ℝ Y))))))

omit [FiniteDimensional ℝ Y] [BorelSpace Y] [μ.IsAddHaarMeasure] in
lemma rate_nonneg (A s M : ℝ) : 0 ≤ rate μ A s M :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- The mean of one side of a factor over the point itself. -/
lemma lintegral_side_le [DecidableEq ι] {A s q M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hq : 0 < q)
    (hs : (Module.finrank ℝ Y : ℝ) + 1 < s) {ν : Measure Y} [IsProbabilityMeasure ν]
    (hν : ν ≤ ENNReal.ofReal M • μ) {r : ι → ι → ℝ} {B : Finset ι} {i : ι} (hi : i ∉ B)
    {σ' : ι → ℕ} (hσ' : Set.InjOn σ' B) (hr : ∀ j ∈ B, 2 * q + 2 * q * σ' j ≤ r i j)
    (y : ι → Y) :
    ∫⁻ u, side A s r B i (Function.update y i u) ∂ν ≤ ENNReal.ofReal
      (1 + A * (M * (wtc μ s * zet (2 * q) q (s - Module.finrank ℝ Y)))) := by
  have hq2 : 0 < 2 * q := by linarith
  have hr0 : ∀ j ∈ B, 0 < r i j := fun j hj ↦ lt_of_lt_of_le (by positivity) (hr j hj)
  have hw := wtc_nonneg μ s
  have e : ∀ u, side A s r B i (Function.update y i u)
      = 1 + ∑ j ∈ B, ENNReal.ofReal A * ENNReal.ofReal (wt s (r i j) (u - y j)) := by
    intro u
    unfold side
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [Function.update_self, Function.update_of_ne hji, ENNReal.ofReal_mul hA]
  have m₀ : ∀ j, Measurable fun u : Y ↦ ENNReal.ofReal (wt s (r i j) (u - y j)) := fun j ↦
    ((measurable_wt s (r i j)).comp (measurable_id.sub_const (y j))).ennreal_ofReal
  have m₁ : ∀ j, Measurable fun u : Y ↦
      ENNReal.ofReal A * ENNReal.ofReal (wt s (r i j) (u - y j)) := fun j ↦ (m₀ j).const_mul _
  have one : ∀ j ∈ B, ∫⁻ u, ENNReal.ofReal A * ENNReal.ofReal (wt s (r i j) (u - y j)) ∂ν
      ≤ ENNReal.ofReal (A * (M * (wtc μ s * r i j ^ (-(s - Module.finrank ℝ Y))))) := by
    intro j hj
    rw [lintegral_const_mul _ (m₀ j), ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hM, neg_sub]
    exact mul_le_mul_right (lintegral_wt_le μ hν (by linarith) (hr0 j hj) (y j)) _
  have h0 : ∀ j ∈ B, 0 ≤ A * (M * (wtc μ s * r i j ^ (-(s - Module.finrank ℝ Y)))) :=
    fun j hj ↦ mul_nonneg hA (mul_nonneg hM (mul_nonneg hw (Real.rpow_nonneg (hr0 j hj).le _)))
  have key : ∑ j ∈ B, A * (M * (wtc μ s * r i j ^ (-(s - Module.finrank ℝ Y))))
      ≤ A * (M * (wtc μ s * zet (2 * q) q (s - Module.finrank ℝ Y))) := by
    rw [← mul_sum, ← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_rpow_le_zet hq2 hq (by linarith) B hσ' hr) hw) hM) hA
  calc ∫⁻ u, side A s r B i (Function.update y i u) ∂ν
      = 1 + ∑ j ∈ B, ∫⁻ u, ENNReal.ofReal A * ENNReal.ofReal (wt s (r i j) (u - y j)) ∂ν := by
        simp_rw [e]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum B fun j _ ↦ m₁ j]
    _ ≤ 1 + ∑ j ∈ B, ENNReal.ofReal
          (A * (M * (wtc μ s * r i j ^ (-(s - Module.finrank ℝ Y))))) :=
        add_le_add_right (sum_le_sum one) _
    _ = ENNReal.ofReal
          (1 + ∑ j ∈ B, A * (M * (wtc μ s * r i j ^ (-(s - Module.finrank ℝ Y))))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg h0, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (sum_nonneg h0)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (add_le_add_right key _)

/-- **A CHAIN OF SMEARED INSERTIONS**: the mean of the product of the factors of all the points is
    at most a constant of the ends times the power of the number of insertions, each of which costs
    `rate * (1 + q ^ (-(s - d / 2)))`. -/
theorem chain_bound [Fintype ι] [DecidableEq ι] (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (ν i)] {A s q δ δ' M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hq : 0 < q)
    (hδ : 0 < δ) (hδ' : 0 < δ') (hs : (Module.finrank ℝ Y : ℝ) + 1 < s) (T : Finset ι)
    (hν : ∀ i ∈ T, ν i ≤ ENNReal.ofReal M • μ) {r : ι → ι → ℝ} {σ : ι → ℕ} (hσ : Set.InjOn σ T)
    (h1 : ∀ i ∈ T, ∀ j ∈ T, σ i < σ j →
      2 * q * ((σ j : ℝ) - σ i) ≤ r i j ∧ 2 * q * ((σ j : ℝ) - σ i) ≤ r j i)
    (h2 : ∀ e, e ∉ T → ∃ σ' : ι → ℕ, Set.InjOn σ' T ∧
      ∀ i ∈ T, δ + 2 * q * σ' i ≤ r e i ∧ δ + 2 * q * σ' i ≤ r i e)
    (h3 : ∀ e, e ∉ T → ∀ e', e' ∉ T → e ≠ e' → δ' ≤ r e e') :
    ∫⁻ y, ∏ i, ENNReal.ofReal (fac A s r y i) ∂(Measure.pi ν)
      ≤ ENNReal.ofReal (endC A s q δ δ' Tᶜ.card) * ENNReal.ofReal
        (rate μ A s M * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2)))) ^ T.card := by
  have hd0 : (0 : ℝ) ≤ Module.finrank ℝ Y := Nat.cast_nonneg _
  have hs1 : 1 < s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hq2 : 0 < 2 * q := by linarith
  have z0 : 0 ≤ zet δ q s := zet_nonneg hδ hq s
  have hw := wtc_nonneg μ s
  obtain ⟨L, hLdef⟩ : ∃ L : ι → Finset ι, ∀ i, L i = {j ∈ T | σ j < σ i} := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : ι → Finset ι, ∀ i, U i = {j ∈ T | σ i < σ j} := ⟨_, fun _ ↦ rfl⟩
  have mL : ∀ i j, j ∈ L i ↔ j ∈ T ∧ σ j < σ i := fun i j ↦ by rw [hLdef, mem_filter]
  have mU : ∀ i j, j ∈ U i ↔ j ∈ T ∧ σ i < σ j := fun i j ↦ by rw [hUdef, mem_filter]
  -- the distances to the earlier and to the later places
  have rL : ∀ i ∈ T, ∀ j ∈ L i, 2 * q + 2 * q * ((σ i - σ j - 1 : ℕ) : ℝ) ≤ r i j := by
    intro i hi j hj
    obtain ⟨hjT, hlt⟩ := (mL i j).mp hj
    have e : ((σ i - σ j - 1 : ℕ) : ℝ) = (σ i : ℝ) - σ j - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hlt.le, Nat.cast_one]
    calc 2 * q + 2 * q * ((σ i - σ j - 1 : ℕ) : ℝ) = 2 * q * ((σ i : ℝ) - σ j) := by rw [e]; ring
      _ ≤ r i j := (h1 j hjT i hi hlt).2
  have rU : ∀ i ∈ T, ∀ j ∈ U i, 2 * q + 2 * q * ((σ j - σ i - 1 : ℕ) : ℝ) ≤ r i j := by
    intro i hi j hj
    obtain ⟨hjT, hlt⟩ := (mU i j).mp hj
    have e : ((σ j - σ i - 1 : ℕ) : ℝ) = (σ j : ℝ) - σ i - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hlt.le, Nat.cast_one]
    calc 2 * q + 2 * q * ((σ j - σ i - 1 : ℕ) : ℝ) = 2 * q * ((σ j : ℝ) - σ i) := by rw [e]; ring
      _ ≤ r i j := (h1 i hi j hjT hlt).1
  have iL : ∀ i ∈ T, Set.InjOn (fun j ↦ σ i - σ j - 1) (L i) := by
    intro i _ j hj j' hj' h
    obtain ⟨a1, a2⟩ := (mL i j).mp hj
    obtain ⟨b1, b2⟩ := (mL i j').mp hj'
    refine hσ a1 b1 ?_
    have h' : σ i - σ j - 1 = σ i - σ j' - 1 := h
    omega
  have iU : ∀ i ∈ T, Set.InjOn (fun j ↦ σ j - σ i - 1) (U i) := by
    intro i _ j hj j' hj' h
    obtain ⟨a1, a2⟩ := (mU i j).mp hj
    obtain ⟨b1, b2⟩ := (mU i j').mp hj'
    refine hσ a1 b1 ?_
    have h' : σ j - σ i - 1 = σ j' - σ i - 1 := h
    omega
  have pL : ∀ i ∈ T, ∀ j ∈ L i, 0 ≤ r i j := fun i hi j hj ↦
    (by positivity : (0 : ℝ) ≤ 2 * q + 2 * q * ((σ i - σ j - 1 : ℕ) : ℝ)).trans (rL i hi j hj)
  have pU : ∀ i ∈ T, ∀ j ∈ U i, 0 ≤ r i j := fun i hi j hj ↦
    (by positivity : (0 : ℝ) ≤ 2 * q + 2 * q * ((σ j - σ i - 1 : ℕ) : ℝ)).trans (rU i hi j hj)
  -- the product, point by point
  have point : ∀ y : ι → Y, ∏ i, ENNReal.ofReal (fac A s r y i)
      ≤ ENNReal.ofReal (endC A s q δ δ' Tᶜ.card)
        * ∏ i ∈ T, (side A s r (L i) i y + side A s r (U i) i y) := by
    intro y
    have hin : ∀ i ∈ T, ENNReal.ofReal (fac A s r y i)
        ≤ (side A s r (L i) i y + side A s r (U i) i y)
          * ENNReal.ofReal (Real.exp (A * ∑ e ∈ Tᶜ, r i e ^ (-s))) := by
      intro i hi
      have x0 : 0 ≤ A * ∑ j ∈ L i, wt s (r i j) (y i - y j) :=
        mul_nonneg hA (sum_nonneg fun j hj ↦ wt_nonneg (pL i hi j hj) _)
      have w0 : 0 ≤ A * ∑ j ∈ U i, wt s (r i j) (y i - y j) :=
        mul_nonneg hA (sum_nonneg fun j hj ↦ wt_nonneg (pU i hi j hj) _)
      have re : ∀ e ∈ Tᶜ, 0 < r i e := by
        intro e he
        obtain ⟨σ', _, hr'⟩ := h2 e (mem_compl.mp he)
        exact lt_of_lt_of_le (by positivity) (hr' i hi).2
      have zz : A * ∑ j ∈ Tᶜ, wt s (r i j) (y i - y j) ≤ A * ∑ e ∈ Tᶜ, r i e ^ (-s) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e he ↦ wt_le hs0 (re e he) _) hA
      have z' : 0 ≤ A * ∑ e ∈ Tᶜ, r i e ^ (-s) :=
        mul_nonneg hA (sum_nonneg fun e he ↦ Real.rpow_nonneg (re e he).le _)
      rw [side_eq hA (pL i hi), side_eq hA (pU i hi),
        ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold fac
      rw [sum_erase_split T hσ hi, ← hLdef, ← hUdef, mul_add, mul_add]
      exact split_exp x0 w0 z' zz
    have hout : ∀ i ∈ Tᶜ, ENNReal.ofReal (fac A s r y i)
        ≤ ENNReal.ofReal (1 + A * (zet δ q s + Tᶜ.card * δ' ^ (-s))) := by
      intro i hi
      have hiT := mem_compl.mp hi
      obtain ⟨σ', hσ', hr'⟩ := h2 i hiT
      refine ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hA) _)
      have e : (univ.erase i : Finset ι) = T ∪ Tᶜ.erase i := by
        ext j
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
        constructor
        · intro h
          by_cases hj : j ∈ T
          · exact Or.inl hj
          · exact Or.inr ⟨h, hj⟩
        · rintro (h | h)
          · exact fun e ↦ hiT (e ▸ h)
          · exact h.1
      have d : Disjoint T (Tᶜ.erase i) := disjoint_left.mpr fun j hj h ↦
        (mem_compl.mp (mem_of_mem_erase h)) hj
      rw [e, sum_union d]
      refine add_le_add ?_ ?_
      · refine (sum_le_sum fun j hj ↦ wt_le hs0 (lt_of_lt_of_le ?_ (hr' j hj).1) _).trans
          (sum_rpow_le_zet hδ hq hs1 T hσ' fun j hj ↦ (hr' j hj).1)
        positivity
      · calc ∑ j ∈ Tᶜ.erase i, wt s (r i j) (y i - y j)
            ≤ ∑ _j ∈ Tᶜ.erase i, δ' ^ (-s) := by
              refine sum_le_sum fun j hj ↦ ?_
              have hj' := h3 i hiT j (mem_compl.mp (mem_of_mem_erase hj))
                (ne_of_mem_erase hj).symm
              exact (wt_le hs0 (hδ'.trans_le hj') _).trans
                (Real.rpow_le_rpow_of_nonpos hδ' hj' (by linarith))
          _ = ((Tᶜ.erase i).card : ℝ) * δ' ^ (-s) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (Tᶜ.card : ℝ) * δ' ^ (-s) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
                (Real.rpow_nonneg hδ'.le _)
    have hsum : ∑ i ∈ T, A * ∑ e ∈ Tᶜ, r i e ^ (-s) ≤ A * (Tᶜ.card * zet δ q s) := by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ hA
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun e he ↦ ?_
      obtain ⟨σ', hσ', hr'⟩ := h2 e (mem_compl.mp he)
      exact sum_rpow_le_zet hδ hq hs1 T hσ' fun j hj ↦ (hr' j hj).2
    have hD : 0 ≤ 1 + A * (zet δ q s + Tᶜ.card * δ' ^ (-s)) := by
      have : 0 ≤ δ' ^ (-s) := Real.rpow_nonneg hδ'.le _
      positivity
    calc ∏ i, ENNReal.ofReal (fac A s r y i)
        = (∏ i ∈ T, ENNReal.ofReal (fac A s r y i))
          * ∏ i ∈ Tᶜ, ENNReal.ofReal (fac A s r y i) := (prod_mul_prod_compl T _).symm
      _ ≤ (∏ i ∈ T, (side A s r (L i) i y + side A s r (U i) i y)
            * ENNReal.ofReal (Real.exp (A * ∑ e ∈ Tᶜ, r i e ^ (-s))))
          * ENNReal.ofReal (1 + A * (zet δ q s + Tᶜ.card * δ' ^ (-s))) ^ Tᶜ.card :=
          mul_le_mul' (prod_le_prod hin) (prod_le_pow_card _ _ _ hout)
      _ = (∏ i ∈ T, (side A s r (L i) i y + side A s r (U i) i y))
            * ENNReal.ofReal (Real.exp (∑ i ∈ T, A * ∑ e ∈ Tᶜ, r i e ^ (-s)))
          * ENNReal.ofReal (1 + A * (zet δ q s + Tᶜ.card * δ' ^ (-s))) ^ Tᶜ.card := by
          rw [prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
            ← Real.exp_sum]
      _ ≤ (∏ i ∈ T, (side A s r (L i) i y + side A s r (U i) i y))
            * ENNReal.ofReal (Real.exp (A * (Tᶜ.card * zet δ q s)))
          * ENNReal.ofReal (1 + A * (zet δ q s + Tᶜ.card * δ' ^ (-s))) ^ Tᶜ.card :=
          mul_le_mul_left (mul_le_mul_right
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum)) _) _
      _ = _ := by
          unfold endC
          rw [ENNReal.ofReal_mul (pow_nonneg hD _), ENNReal.ofReal_pow hD]
          ring
  -- the constants
  obtain ⟨p1, p2, p3⟩ := powers hq hd0 hs
  have c1 : 0 ≤ A * (2 ^ (-s) * zet 1 (1 / 2) s) :=
    mul_nonneg hA (mul_nonneg (by positivity) (zet_nonneg one_pos (by norm_num) _))
  have c2 : 0 ≤ A * (M * (wtc μ s * (2 ^ (-(s - Module.finrank ℝ Y))
      * zet 1 (1 / 2) (s - Module.finrank ℝ Y)))) :=
    mul_nonneg hA (mul_nonneg hM (mul_nonneg hw
      (mul_nonneg (by positivity) (zet_nonneg one_pos (by norm_num) _))))
  have eS : 1 + A * zet (2 * q) q s = 1 + A * (2 ^ (-s) * zet 1 (1 / 2) s) * q ^ (-s) := by
    rw [zet_two_mul hq]
    ring
  have eI : 1 + A * (M * (wtc μ s * zet (2 * q) q (s - Module.finrank ℝ Y)))
      = 1 + A * (M * (wtc μ s * (2 ^ (-(s - Module.finrank ℝ Y))
        * zet 1 (1 / 2) (s - Module.finrank ℝ Y)))) * q ^ (-(s - Module.finrank ℝ Y)) := by
    rw [zet_two_mul hq]
    ring
  have hW : 0 ≤ q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2)) := Real.rpow_nonneg hq.le _
  have hJ : ENNReal.ofReal (1 + A * zet (2 * q) q s) * ENNReal.ofReal
        (1 + A * (M * (wtc μ s * zet (2 * q) q (s - Module.finrank ℝ Y))))
      ≤ ENNReal.ofReal (rate μ A s M / 2
        * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2)))) ^ 2 := by
    have r0 : 0 ≤ rate μ A s M / 2 := div_nonneg (rate_nonneg μ A s M) two_pos.le
    have x1 : 0 ≤ A * (2 ^ (-s) * zet 1 (1 / 2) s) * q ^ (-s) :=
      mul_nonneg c1 (Real.rpow_nonneg hq.le _)
    rw [eS, eI, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((two_sides_le c1 c2 (Real.rpow_nonneg hq.le _)
      (Real.rpow_nonneg hq.le _) hW p1 p2 p3).trans (le_of_eq ?_))
    unfold rate
    ring
  calc ∫⁻ y, ∏ i, ENNReal.ofReal (fac A s r y i) ∂(Measure.pi ν)
      ≤ ∫⁻ y, ENNReal.ofReal (endC A s q δ δ' Tᶜ.card)
        * ∏ i ∈ T, (side A s r (L i) i y + side A s r (U i) i y) ∂(Measure.pi ν) :=
        lintegral_mono point
    _ = ENNReal.ofReal (endC A s q δ δ' Tᶜ.card)
        * ∫⁻ y, ∏ i ∈ T, (side A s r (L i) i y + side A s r (U i) i y) ∂(Measure.pi ν) :=
        lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ ↦
          (measurable_side A s r (L i) i).add (measurable_side A s r (U i) i))
    _ ≤ ENNReal.ofReal (endC A s q δ δ' Tᶜ.card)
        * (2 * ENNReal.ofReal (rate μ A s M / 2
          * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2))))) ^ T.card := by
        refine mul_le_mul_right (lintegral_prod_add_le ν (τ := fun i ↦ (σ i : ℝ))
          (a := fun i ↦ side A s r (L i) i) (b := fun i ↦ side A s r (U i) i)
          (fun i ↦ measurable_side A s r (L i) i) (fun i ↦ measurable_side A s r (U i) i) T
          (fun i hi j hj h ↦ hσ hi hj (Nat.cast_injective h)) ?_ ?_ ?_ ?_ ?_ ?_ hJ) _
        · intro c _ e _ h y u
          have h' : σ c < σ e := Nat.cast_lt.mp h
          exact side_update (fun hm ↦ lt_asymm h' ((mL c e).mp hm).2)
            (fun hce ↦ by rw [hce] at h'; exact lt_irrefl _ h') y u
        · intro c _ e _ h y u
          have h' : σ e < σ c := Nat.cast_lt.mp h
          exact side_update (fun hm ↦ lt_asymm h' ((mU c e).mp hm).2)
            (fun hce ↦ by rw [hce] at h'; exact lt_irrefl _ h') y u
        · exact fun c hc y ↦ lintegral_side_le μ hA hM hq hs (hν c hc)
            (fun hm ↦ lt_irrefl _ ((mL c c).mp hm).2) (iL c hc) (rL c hc) y
        · exact fun c hc y ↦ lintegral_side_le μ hA hM hq hs (hν c hc)
            (fun hm ↦ lt_irrefl _ ((mU c c).mp hm).2) (iU c hc) (rU c hc) y
        · exact fun c hc y ↦ side_le hA hq hs1 (iL c hc) (rL c hc) y
        · exact fun c hc y ↦ side_le hA hq hs1 (iU c hc) (rU c hc) y
    _ = _ := by
        have e2 : 2 * ENNReal.ofReal (rate μ A s M / 2
            * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2))))
            = ENNReal.ofReal (rate μ A s M
              * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2)))) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
        rw [e2]

/-- **THE MEAN OF A FUNCTION BOUNDED BY THE FACTORS** of a chain with its ends. -/
theorem abs_integral_le_of_chain [Fintype ι] [DecidableEq ι] (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (ν i)] {A s q δ δ' M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hq : 0 < q)
    (hδ : 0 < δ) (hδ' : 0 < δ') (hs : (Module.finrank ℝ Y : ℝ) + 1 < s) (T : Finset ι)
    (hν : ∀ i ∈ T, ν i ≤ ENNReal.ofReal M • μ) {r : ι → ι → ℝ} (hr0 : ∀ i j, i ≠ j → 0 ≤ r i j)
    {σ : ι → ℕ} (hσ : Set.InjOn σ T)
    (h1 : ∀ i ∈ T, ∀ j ∈ T, σ i < σ j →
      2 * q * ((σ j : ℝ) - σ i) ≤ r i j ∧ 2 * q * ((σ j : ℝ) - σ i) ≤ r j i)
    (h2 : ∀ e, e ∉ T → ∃ σ' : ι → ℕ, Set.InjOn σ' T ∧
      ∀ i ∈ T, δ + 2 * q * σ' i ≤ r e i ∧ δ + 2 * q * σ' i ≤ r i e)
    (h3 : ∀ e, e ∉ T → ∀ e', e' ∉ T → e ≠ e' → δ' ≤ r e e')
    {F : (ι → Y) → ℝ} {B : ℝ} (hB : 0 ≤ B) (hF : ∀ y, |F y| ≤ B * ∏ i, fac A s r y i) :
    |∫ y, F y ∂(Measure.pi ν)| ≤ B * (endC A s q δ δ' Tᶜ.card
      * (rate μ A s M * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2)))) ^ T.card) := by
  have hf0 : ∀ (y : ι → Y) (i : ι), 0 ≤ fac A s r y i := fun y i ↦
    add_nonneg zero_le_one (mul_nonneg hA (sum_nonneg fun j hj ↦
      wt_nonneg (hr0 i j (ne_of_mem_erase hj).symm) _))
  have hE := endC_nonneg (s := s) hA hq hδ hδ' Tᶜ.card
  have hR : 0 ≤ rate μ A s M * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2))) :=
    mul_nonneg (rate_nonneg μ A s M) (add_nonneg zero_le_one (Real.rpow_nonneg hq.le _))
  have h := norm_integral_le_lintegral_norm (μ := Measure.pi ν) F
  rw [Real.norm_eq_abs] at h
  refine h.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc ∫⁻ y, ENNReal.ofReal ‖F y‖ ∂(Measure.pi ν)
      ≤ ∫⁻ y, ENNReal.ofReal B * ∏ i, ENNReal.ofReal (fac A s r y i) ∂(Measure.pi ν) := by
        refine lintegral_mono fun y ↦ ?_
        change ENNReal.ofReal ‖F y‖ ≤ ENNReal.ofReal B * ∏ i, ENNReal.ofReal (fac A s r y i)
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf0 y i, ← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (hF y)
    _ = ENNReal.ofReal B * ∫⁻ y, ∏ i, ENNReal.ofReal (fac A s r y i) ∂(Measure.pi ν) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (endC A s q δ δ' Tᶜ.card) * ENNReal.ofReal
        (rate μ A s M * (1 + q ^ (-(s - (Module.finrank ℝ Y : ℝ) / 2)))) ^ T.card) :=
        mul_le_mul_right (chain_bound μ ν hA hM hq hδ hδ' hs T hν hσ h1 h2 h3) _
    _ = _ := by rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hE, ENNReal.ofReal_pow hR]

end Chain

end

end Aperanton.ChainOfSmearedInsertions4D
