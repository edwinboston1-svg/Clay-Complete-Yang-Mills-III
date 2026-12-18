/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

/-!
# The multiplicative law of the comparison under a slice energy read at every slice

Wilson's theory of a compact group on the circles `L` and `2L` over one spatial box `Ms`, with
one continuous gauge-invariant function `o` of a time slice, `0 ≤ o ≤ c`, added to the action
with a factor `τ` at every slice of each circle:

`D(τ) = 2 log Z_L(τ) - log Z_{2L}(τ)`,  `Z_n(τ) = ∫ exp (S_β(U) + τ ∑_t o (slice t of U))`.

`D(0)` is the comparison `exactAxis0Defect G R β L Ms` of Wilson's theory itself.

## What is proved

* **The shift of the mean of the slice function at every tilt**
  (`tilted_slice_shift_abs_le`). For an even `L` and every real `τ`, the means of `o` at a
  slice of the circle `2L` and at a slice of the circle `L`, both under the tilted weights,
  differ by at most `c (exp D(τ) - 1)`. The tilted theory has a transfer matrix of Gram form
  with the multiplier `exp (τ o)` at the slice, so the trace inequality of the module of the
  linear shift applies at every tilt, with the comparison of the tilted theory itself on the
  right.
* **The slope of the comparison along the tilt** (`hasDerivAt_sliceTiltDefect`,
  `abs_sliceTiltSlope_le`): `|D'(τ)| ≤ 2 L c (exp D(τ) - 1)`.
* **The multiplicative law** (`one_sub_exp_neg_sliceTiltDefect_le`,
  `mul_exp_neg_le_one_sub_exp_neg_sliceTiltDefect`): for `T ≥ 0`,

  `(1 - exp (-D(0))) exp (-2 L c T) ≤ 1 - exp (-D(T)) ≤ (1 - exp (-D(0))) exp (2 L c T)`.

  The loss is a factor on `1 - exp (-D)`; no second-order term of the energy enters.
* **The step of the comparison from two bounds of the coarse weights by one slice energy**
  (`comparison_step_le_of_slice_potential`, `comparison_step_mul_law_of_slice_potential`,
  `comparison_step_le_of_slice_potential_of_cold`). At the even side `2N`, with `P_h`, `P_f`
  of the totals of the two boxes of the side `4N` at `y'`, `E` the sum of `o` over every
  slice of each box, `P_h ≤ exp (κ_h + E) W` and `exp (κ_f + E) W ≤ P_f` (`W` Wilson's weight
  at `y`):

  `1 - exp (-(A(y'; 4N) - (2 κ_h - κ_f))) ≤ (1 - exp (-A(y; 2N))) exp (2 (2N) c)`,

  and `A(y'; 4N) ≤ 2 κ_h - κ_f + 2 a exp (2 (2N) c)` when `A(y; 2N) ≤ a` and
  `a exp (2 (2N) c) ≤ 1/2`.
* **The gap** (`simple_gap_along_lastCold_and_tendsto_of_slice_potential`). For every compact
  connected simple Lie group: cold boxes at unbounded couplings, the mass gap
  `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and the
  divergence of those couplings, from the two bounds at every coupling
  `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`, at a colder coupling of
  `[0, β_f - Δ]`, with `(68/490000) exp (2 (2N) c) ≤ 1/2` and
  `2 κ_h - κ_f + 2 (68/490000) exp (2 (2N) c) ≤ 1/45`.
* **The gap at a depth that is a function of the side**
  (`simple_gap_along_lastCold_and_tendsto_of_slice_potential_at_a_depth`). The same three
  conclusions with the two bounds asked on the boxes of the side `2K`, `K = 2 ^ J N · N`,
  `J` any function of the side, and `b = (68/700) ^ (2 ^ (J N + 1)) / 68` in the place of
  `68/490000`: `b exp (2 (2K) c) ≤ 1/2` and `2 κ_h - κ_f + 2 b exp (2 (2K) c) ≤ 1/45`. The
  first holds when `2 (2K) c ≤ 2 ^ (J N + 1) log (700/68) + log 34`, so the supremum of the
  slice function may be of the order of `1/N` at every depth.

## The constants

`2 L c` is twice the supremum of the energy `∑_t o (slice t)` of the circle `L`. The first-order
comparison used is: `f' ≤ K (exp f - 1)` on `[0, T]` gives
`1 - exp (-f T) ≤ (1 - exp (-f 0)) exp (K T)` (`one_sub_exp_neg_le_mul_exp_of_deriv_le`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.TraceRung
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D (insGram_posSemidef)
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D (expZ expMean expZ_pos
  hasDerivAt_log_expZ_tilt)
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D (continuous_wilsonAction4D_tilt)
open Aperanton.FineFibreGaussianShift4D (ymExpect4D_pos_of_pos integral_linkHaar4D_pos)
open Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
  (abs_trace_shift_le tendsto_trace_sq_div_trace_double)
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
  (simple_unboundedCold_of_doubled_step_below)
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
  (deepBar deepBar_pos simple_unboundedCold_of_deep_step_below)

noncomputable section

/-! ## Part 1. Real numbers -/

/-- **The first-order comparison.** If `f' ≤ K (exp f - 1)` on `[0, T]`, then
    `1 - exp (-f T) ≤ (1 - exp (-f 0)) exp (K T)`. -/
theorem one_sub_exp_neg_le_mul_exp_of_deriv_le {f f' : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, f' t ≤ K * (Real.exp (f t) - 1)) :
    1 - Real.exp (-f T) ≤ (1 - Real.exp (-f 0)) * Real.exp (K * T) := by
  have hgd : ∀ t : ℝ, HasDerivAt (fun t ↦ (1 - Real.exp (-f t)) * Real.exp (-(K * t)))
      (f' t * Real.exp (-f t) * Real.exp (-(K * t)) +
        (1 - Real.exp (-f t)) * (-K * Real.exp (-(K * t)))) t := by
    intro t
    have h1 : HasDerivAt (fun t ↦ Real.exp (-f t)) (Real.exp (-f t) * (-f' t)) t :=
      ((hf t).neg).exp
    have h2 : HasDerivAt (fun t ↦ 1 - Real.exp (-f t)) (-(Real.exp (-f t) * (-f' t))) t :=
      h1.const_sub 1
    have h3 : HasDerivAt (fun t : ℝ ↦ -(K * t)) (-K) t := by
      have h30 : HasDerivAt (fun t : ℝ ↦ K * t) (K * 1) t := (hasDerivAt_id t).const_mul K
      rw [mul_one] at h30
      exact h30.neg
    have h4 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(K * t))) (Real.exp (-(K * t)) * (-K)) t :=
      h3.exp
    have h5 := h2.mul h4
    convert h5 using 1
    ring
  have hanti : AntitoneOn (fun t ↦ (1 - Real.exp (-f t)) * Real.exp (-(K * t)))
      (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ ↦ (hgd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hgd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hgd t).deriv]
    have hb := hbd t ⟨ht.1.le, ht.2.le⟩
    have he : 0 < Real.exp (-f t) := Real.exp_pos _
    have hk : 0 < Real.exp (-(K * t)) := Real.exp_pos _
    have hee : Real.exp (f t) * Real.exp (-f t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : f' t * Real.exp (-f t) ≤ K * (1 - Real.exp (-f t)) := by
      have h10 := mul_le_mul_of_nonneg_right hb he.le
      have h11 : K * (Real.exp (f t) - 1) * Real.exp (-f t) = K * (1 - Real.exp (-f t)) := by
        rw [mul_assoc, sub_mul, hee, one_mul]
      rw [h11] at h10
      exact h10
    have h2 := mul_le_mul_of_nonneg_right h1 hk.le
    have h3 : (1 - Real.exp (-f t)) * (-K * Real.exp (-(K * t))) =
        -(K * (1 - Real.exp (-f t)) * Real.exp (-(K * t))) := by ring
    rw [h3]
    linarith
  have hle := hanti (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Set.Icc 0 T) (⟨hT, le_rfl⟩ : T ∈ Set.Icc 0 T) hT
  have hle' : (1 - Real.exp (-f T)) * Real.exp (-(K * T)) ≤ 1 - Real.exp (-f 0) := by
    have h0 : (1 - Real.exp (-f 0)) * Real.exp (-(K * 0)) = 1 - Real.exp (-f 0) := by
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [← h0]
    exact hle
  have hk : 0 < Real.exp (K * T) := Real.exp_pos _
  have hkk : Real.exp (-(K * T)) * Real.exp (K * T) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc 1 - Real.exp (-f T)
      = (1 - Real.exp (-f T)) * Real.exp (-(K * T)) * Real.exp (K * T) := by
        rw [mul_assoc, hkk, mul_one]
    _ ≤ (1 - Real.exp (-f 0)) * Real.exp (K * T) := mul_le_mul_of_nonneg_right hle' hk.le

/-- **The first-order comparison from below.** If `-(K (exp f - 1)) ≤ f'` on `[0, T]`, then
    `(1 - exp (-f 0)) exp (-(K T)) ≤ 1 - exp (-f T)`. -/
theorem mul_exp_neg_le_one_sub_exp_neg_of_le_deriv {f f' : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, -(K * (Real.exp (f t) - 1)) ≤ f' t) :
    (1 - Real.exp (-f 0)) * Real.exp (-(K * T)) ≤ 1 - Real.exp (-f T) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t ↦ f (T - t)) (-(f' (T - t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ T - t) (-(1 : ℝ)) t := (hasDerivAt_id t).const_sub T
    have h2 : HasDerivAt (fun t : ℝ ↦ f (T - t)) (f' (T - t) * -1) t := (hf (T - t)).comp t h1
    rw [mul_neg, mul_one] at h2
    exact h2
  have h := one_sub_exp_neg_le_mul_exp_of_deriv_le (f := fun t ↦ f (T - t))
    (f' := fun t ↦ -(f' (T - t))) (K := K) hT hg (fun t ht ↦ by
      have h1 := hbd (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith)
  simp only [sub_self, sub_zero] at h
  have hk : 0 < Real.exp (-(K * T)) := Real.exp_pos _
  have hkk : Real.exp (K * T) * Real.exp (-(K * T)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 - Real.exp (-f 0)) * Real.exp (-(K * T))
      ≤ (1 - Real.exp (-f T)) * Real.exp (K * T) * Real.exp (-(K * T)) :=
        mul_le_mul_of_nonneg_right h hk.le
    _ = 1 - Real.exp (-f T) := by rw [mul_assoc, hkk, mul_one]

/-- `z (x / z) = x`. -/
lemma mul_div_self_cancel {z x : ℝ} (hz : z ≠ 0) : z * (x / z) = x := by
  field_simp

/-- A function with a positive integral is integrable. -/
lemma integrable_of_integral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hni
  rw [integral_undef hni] at h
  exact lt_irrefl _ h

/-- From `p ≤ exp κ i`: `log p ≤ κ + log i`. -/
lemma log_le_add_log_of_le_exp_mul {p i κ : ℝ} (hp : 0 < p) (hi : 0 < i)
    (h : p ≤ Real.exp κ * i) : Real.log p ≤ κ + Real.log i := by
  have h1 := Real.log_le_log hp h
  rwa [Real.log_mul (Real.exp_pos κ).ne' hi.ne', Real.log_exp] at h1

/-- From `exp κ i ≤ p`: `κ + log i ≤ log p`. -/
lemma add_log_le_log_of_exp_mul_le {p i κ : ℝ} (hi : 0 < i)
    (h : Real.exp κ * i ≤ p) : κ + Real.log i ≤ Real.log p := by
  have h1 := Real.log_le_log (mul_pos (Real.exp_pos κ) hi) h
  rwa [Real.log_mul (Real.exp_pos κ).ne' hi.ne', Real.log_exp] at h1

/-- From `1 - exp (-x) ≤ w` with `0 ≤ w ≤ 1/2`: `x ≤ 2 w`. -/
lemma le_two_mul_of_one_sub_exp_neg_le {x w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2)
    (h : 1 - Real.exp (-x) ≤ w) : x ≤ 2 * w := by
  have hE := Real.add_one_le_exp (2 * w)
  have hprod : Real.exp (-(2 * w)) * Real.exp (2 * w) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg : 0 < Real.exp (-(2 * w)) := Real.exp_pos _
  have h1 : 1 ≤ (1 - w) * Real.exp (2 * w) := by
    nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ 1 - 2 * w),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - w) (sub_nonneg.mpr hE)]
  have hkey : Real.exp (-(2 * w)) ≤ 1 - w := by
    calc Real.exp (-(2 * w)) = Real.exp (-(2 * w)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(2 * w)) * ((1 - w) * Real.exp (2 * w)) :=
          mul_le_mul_of_nonneg_left h1 hneg.le
      _ = 1 - w := by rw [mul_comm (1 - w), ← mul_assoc, hprod, one_mul]
  have h2 : Real.exp (-(2 * w)) ≤ Real.exp (-x) := by linarith
  have h3 := Real.exp_le_exp.mp h2
  linarith

/-- The four ratios of the polynomial model, cleared of the two partition functions. -/
lemma abs_ratio_shift_le_of {aH bH zH aF bF zF c : ℝ} (hzH : 0 < zH) (hzF : 0 < zF)
    (haH : 0 < aH) (haF : 0 < aF)
    (h : |bF / aF - bH / aH| ≤ c * (aH ^ 2 / aF - 1)) :
    |bF / zF / (aF / zF) - bH / zH / (aH / zH)| ≤
      c * (zH ^ 2 / zF * ((aH / zH) ^ 2 / (aF / zF)) - 1) := by
  have hzH' := hzH.ne'
  have hzF' := hzF.ne'
  have haH' := haH.ne'
  have haF' := haF.ne'
  have e1 : bF / zF / (aF / zF) = bF / aF := by
    field_simp
  have e2 : bH / zH / (aH / zH) = bH / aH := by
    field_simp
  have e3 : zH ^ 2 / zF * ((aH / zH) ^ 2 / (aF / zF)) = aH ^ 2 / aF := by
    field_simp
  rw [e1, e2, e3]
  exact h

/-- A sum over the circle `L` taken twice against a sum over the circle `2L`, term by term. -/
lemma abs_two_mul_sum_sub_sum_le {L : ℕ} [NeZero L] [NeZero (2 * L)] (mH : ZMod L → ℝ)
    (mF : ZMod (2 * L) → ℝ) {δ : ℝ}
    (h : ∀ (p : ZMod (2 * L)) (q : ZMod L), |mF p - mH q| ≤ δ) :
    |2 * ∑ q : ZMod L, mH q - ∑ p : ZMod (2 * L), mF p| ≤ 2 * (L : ℝ) * δ := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : ∀ p : ZMod (2 * L), ∑ q : ZMod L, (mH q - mF p) =
      (∑ q : ZMod L, mH q) - (L : ℝ) * mF p := fun p ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hsum : ∑ p : ZMod (2 * L), ∑ q : ZMod L, (mH q - mF p) =
      (L : ℝ) * (2 * ∑ q : ZMod L, mH q - ∑ p : ZMod (2 * L), mF p) := by
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    ring
  have hbound : |∑ p : ZMod (2 * L), ∑ q : ZMod L, (mH q - mF p)| ≤
      ((2 * L : ℕ) : ℝ) * ((L : ℝ) * δ) := by
    calc |∑ p : ZMod (2 * L), ∑ q : ZMod L, (mH q - mF p)|
        ≤ ∑ p : ZMod (2 * L), |∑ q : ZMod L, (mH q - mF p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : ZMod (2 * L), ∑ q : ZMod L, |mH q - mF p| :=
          Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : ZMod (2 * L), ∑ _q : ZMod L, δ :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
            rw [abs_sub_comm]
            exact h p q
      _ = ((2 * L : ℕ) : ℝ) * ((L : ℝ) * δ) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum, abs_mul, abs_of_pos hLpos] at hbound
  have h2 : (L : ℝ) * |2 * ∑ q : ZMod L, mH q - ∑ p : ZMod (2 * L), mF p| ≤
      (L : ℝ) * (2 * (L : ℝ) * δ) := by
    have h20 : ((2 * L : ℕ) : ℝ) * ((L : ℝ) * δ) = (L : ℝ) * (2 * (L : ℝ) * δ) := by
      push_cast
      ring
    rw [← h20]
    exact hbound
  exact le_of_mul_le_mul_left h2 hLpos

/-! ## Part 2. The slice energy -/

/-- The energy of a function of one time slice read at every slice of the circle `L`. -/
def sliceEnergy {G : Type*} {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ}
    (o : (Link3D Ms → G) → ℝ) (U : Link4D (cons4 L Ms) → G) : ℝ :=
  ∑ t : ZMod L, o (sliceAt t U)

lemma continuous_sliceEnergy {G : Type*} [TopologicalSpace G] {L : ℕ} [NeZero L]
    {Ms : Fin 3 → ℕ} {o : (Link3D Ms → G) → ℝ} (ho : Continuous o) :
    Continuous (sliceEnergy (L := L) o) :=
  continuous_finsetSum _ fun t _ ↦ ho.comp (continuous_sliceAt t)

/-- The product of the multipliers `exp (τ o)` of the slices is the exponential of `τ` times
    the energy. -/
lemma prod_exp_slice {G : Type*} {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ}
    (o : (Link3D Ms → G) → ℝ) (τ : ℝ) (U : Link4D (cons4 L Ms) → G) :
    ∏ t : ZMod L, Real.exp (τ * o (sliceAt t U)) = Real.exp (τ * sliceEnergy o U) := by
  unfold sliceEnergy
  rw [← Real.exp_sum, Finset.mul_sum]

/-- The family of slice functions with `e` at every slice and `e f` at the slice `p`. -/
def insAt {X : Type*} {L : ℕ} (p : ZMod L) (e f : X → ℝ) (t : ZMod L) : X → ℝ :=
  if t = p then fun V ↦ e V * f V else e

lemma insAt_self {X : Type*} {L : ℕ} (p : ZMod L) (e f : X → ℝ) :
    insAt p e f p = fun V ↦ e V * f V := by
  simp [insAt]

lemma insAt_ne {X : Type*} {L : ℕ} {p t : ZMod L} (h : t ≠ p) (e f : X → ℝ) :
    insAt p e f t = e := by
  simp [insAt, h]

/-! ## Part 3. Wilson's theory with the slice energy: the polynomial model and its limit -/

section Model

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The weight of the polynomial model is at least one at every configuration. -/
lemma one_le_polyBoltzmann {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    1 ≤ polyBoltzmann4D G R β K U := by
  calc (1 : ℝ) = ∏ _p : Plaquette4D N, (1 : ℝ) := by simp
    _ ≤ ∏ p : Plaquette4D N, wPoly G R β K (plaquetteHolonomy4D U p) :=
      prod_le_prod_real Finset.univ (fun _ ↦ 1)
        (fun p ↦ wPoly G R β K (plaquetteHolonomy4D U p))
        (fun _ _ ↦ zero_le_one)
        (fun p _ ↦ (wPoly_bounds G R hβ K (plaquetteHolonomy4D U p)).1)

/-- The insertion matrix is linear in the inserted function. -/
lemma insGram_const_mul_sub (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {e f : (Link3D Ms → G) → ℝ} (he : Continuous e)
    (hf : Continuous f) (c : ℝ) :
    insGram G Ms R β (K := K) (fun V ↦ c * e V - f V) =
      c • insGram G Ms R β (K := K) e - insGram G Ms R β (K := K) f := by
  funext Γ Δ
  have hp : Continuous fun V : Link3D Ms → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V :=
    (continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Δ)
  have hi1 : Integrable (fun V : Link3D Ms → G ↦
      c * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * e V)) (sliceHaar3D G Ms) :=
    (continuous_const.mul (hp.mul he)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link3D Ms → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * f V) (sliceHaar3D G Ms) :=
    (hp.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [insGram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  ring

/-- The transfer matrix of the polynomial model with the multiplier `exp (τ o)` at the
    slice. -/
def tiltGram (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d)
    (β : ℝ) (o : (Link3D Ms → G) → ℝ) (τ : ℝ) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  insGram G Ms R β (K := K) (fun V ↦ Real.exp (τ * o V))

/-- The insertion of `o` at one slice, with the multiplier `exp (τ o)`. -/
def tiltIns (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d)
    (β : ℝ) (o : (Link3D Ms → G) → ℝ) (τ : ℝ) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  insGram G Ms R β (K := K) (fun V ↦ Real.exp (τ * o V) * o V)

lemma tiltGram_posSemidef (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (K : ℕ)
    (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o) (τ : ℝ) :
    (tiltGram G Ms K R β o τ).PosSemidef := by
  have he : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) :=
    Real.continuous_exp.comp (continuous_const.mul ho)
  exact insGram_posSemidef G Ms R β he fun V ↦ (Real.exp_pos _).le

lemma tiltIns_posSemidef (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (K : ℕ)
    (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (ho0 : ∀ V, 0 ≤ o V) (τ : ℝ) : (tiltIns G Ms K R β o τ).PosSemidef := by
  have he : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) :=
    Real.continuous_exp.comp (continuous_const.mul ho)
  have heo : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) * o V := he.mul ho
  exact insGram_posSemidef G Ms R β heo fun V ↦ mul_nonneg (Real.exp_pos _).le (ho0 V)

lemma smul_tiltGram_sub_tiltIns_posSemidef (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ}
    (K : ℕ) (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    {c : ℝ} (hoc : ∀ V, o V ≤ c) (τ : ℝ) :
    (c • tiltGram G Ms K R β o τ - tiltIns G Ms K R β o τ).PosSemidef := by
  have he : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) :=
    Real.continuous_exp.comp (continuous_const.mul ho)
  have heo : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) * o V := he.mul ho
  have hd : Continuous fun V : Link3D Ms → G ↦
      c * Real.exp (τ * o V) - Real.exp (τ * o V) * o V := (continuous_const.mul he).sub heo
  unfold tiltGram tiltIns
  rw [← insGram_const_mul_sub G Ms R β he heo c]
  refine insGram_posSemidef G Ms R β hd fun V ↦ ?_
  have h1 : 0 ≤ Real.exp (τ * o V) * (c - o V) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hoc V))
  have h2 : c * Real.exp (τ * o V) - Real.exp (τ * o V) * o V =
      Real.exp (τ * o V) * (c - o V) := by ring
  rw [h2]
  exact h1

/-- **The polynomial model with one function at every slice**: the integral is the trace of
    the power of its insertion matrix. -/
lemma poly_integral_prod_eq_trace_pow {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {e : (Link3D Ms → G) → ℝ} (he : Continuous e)
    (heg : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), e (gauge3D g V) = e V) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * ∏ t : ZMod L, e (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      ((insGram G Ms R β (K := K) e) ^ L).trace := by
  have h := poly_insertion_trace G R hβ L Ms (K := K) (fun _ ↦ e) (fun _ ↦ he) (fun _ ↦ heg) 0
  simp only [chainProd_const] at h
  exact h

/-- **The polynomial model with one function at every slice and a second function at one
    slice**: the insertion of the product first, then `L - 1` steps. -/
lemma poly_integral_prod_mul_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {e f : (Link3D Ms → G) → ℝ} (he : Continuous e) (hf : Continuous f)
    (heg : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), e (gauge3D g V) = e V)
    (hfg : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), f (gauge3D g V) = f V) (p : ZMod L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * ((∏ t : ZMod L, e (sliceAt t U)) * f (sliceAt p U))
        ∂(linkHaar4D G (cons4 L Ms))) =
      (insGram G Ms R β (K := K) (fun V ↦ e V * f V) *
        (insGram G Ms R β (K := K) e) ^ (L - 1)).trace := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have hoc : ∀ t : ZMod (n + 1), Continuous (insAt p e f t) := fun t ↦ by
    by_cases h : t = p
    · rw [h, insAt_self]
      exact he.mul hf
    · rw [insAt_ne h]
      exact he
  have hog : ∀ (t : ZMod (n + 1)) (g : Site3D Ms → G) (V : Link3D Ms → G),
      insAt p e f t (gauge3D g V) = insAt p e f t V := fun t g V ↦ by
    by_cases h : t = p
    · rw [h, insAt_self]
      change e (gauge3D g V) * f (gauge3D g V) = e V * f V
      rw [heg g V, hfg g V]
    · rw [insAt_ne h]
      exact heg g V
  have hprod : ∀ U : Link4D (cons4 (n + 1) Ms) → G,
      (∏ t : ZMod (n + 1), e (sliceAt t U)) * f (sliceAt p U) =
        ∏ t : ZMod (n + 1), insAt p e f t (sliceAt t U) := fun U ↦ by
    have h1 : ∀ t : ZMod (n + 1), insAt p e f t (sliceAt t U) =
        e (sliceAt t U) * (if t = p then f (sliceAt p U) else 1) := fun t ↦ by
      by_cases h : t = p
      · subst h
        simp [insAt_self]
      · simp [insAt_ne h, h]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ p]
    simp
  simp_rw [hprod]
  rw [poly_insertion_trace G R hβ (n + 1) Ms (insAt p e f) hoc hog p, Nat.add_sub_cancel]
  congr 1
  have hsplit := chainProd_add
    (fun k : ℕ ↦ insGram G Ms R β (K := K) (insAt p e f (p + (k : ZMod (n + 1))))) 1 n
  rw [Nat.add_comm 1 n] at hsplit
  have hhead : chainProd
      (fun k : ℕ ↦ insGram G Ms R β (K := K) (insAt p e f (p + (k : ZMod (n + 1))))) 1 =
      insGram G Ms R β (K := K) (fun V ↦ e V * f V) := by
    rw [chainProd_succ, chainProd_zero, Matrix.one_mul]
    rw [Nat.cast_zero, add_zero, insAt_self]
  have htail : chainProd (fun k : ℕ ↦ insGram G Ms R β (K := K)
        (insAt p e f (p + ((1 + k : ℕ) : ZMod (n + 1))))) n =
      (insGram G Ms R β (K := K) e) ^ n := by
    rw [← chainProd_const]
    refine chainProd_congr n fun j hj ↦ ?_
    have hne : ((1 + j : ℕ) : ZMod (n + 1)) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h0
    have hpne : p + ((1 + j : ℕ) : ZMod (n + 1)) ≠ p := fun h ↦
      hne (add_left_cancel (a := p) (by rw [add_zero]; exact h))
    change insGram G Ms R β (K := K) (insAt p e f (p + ((1 + j : ℕ) : ZMod (n + 1)))) = _
    rw [insAt_ne hpne]
  rw [hsplit, hhead]
  exact congrArg (fun X ↦ insGram G Ms R β (K := K) (fun V ↦ e V * f V) * X) htail

/-- The integral of the polynomial model with the multiplier `exp (τ o)` at every slice. -/
lemma poly_tilt_integral_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) (τ : ℝ) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * Real.exp (τ * sliceEnergy o U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      ((tiltGram G Ms K R β o τ) ^ L).trace := by
  have he : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) :=
    Real.continuous_exp.comp (continuous_const.mul ho)
  simp_rw [← prod_exp_slice o τ]
  exact poly_integral_prod_eq_trace_pow G R hβ L Ms he fun g V ↦ by
    rw [hog g V]

/-- The same with `o` inserted at one slice. -/
lemma poly_tilt_integral_mul_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) (τ : ℝ)
    (p : ZMod L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * (Real.exp (τ * sliceEnergy o U) * o (sliceAt p U))
        ∂(linkHaar4D G (cons4 L Ms))) =
      (tiltIns G Ms K R β o τ * (tiltGram G Ms K R β o τ) ^ (L - 1)).trace := by
  have he : Continuous fun V : Link3D Ms → G ↦ Real.exp (τ * o V) :=
    Real.continuous_exp.comp (continuous_const.mul ho)
  simp_rw [← prod_exp_slice o τ]
  exact poly_integral_prod_mul_eq_trace G R hβ L Ms he ho
    (fun g V ↦ by
      rw [hog g V])
    hog p

/-- The trace of a power of the tilted transfer matrix is positive. -/
lemma tiltGram_pow_trace_pos {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) (τ : ℝ) :
    0 < ((tiltGram G Ms K R β o τ) ^ L).trace := by
  rw [← poly_tilt_integral_eq_trace G R hβ L Ms ho hog τ]
  exact integral_linkHaar4D_pos
    ((continuous_polyBoltzmann4D G R β K).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sliceEnergy ho))))
    fun U ↦ mul_pos (lt_of_lt_of_le one_pos (one_le_polyBoltzmann G R hβ U)) (Real.exp_pos _)

/-- The mean of the multiplier in the polynomial model. -/
lemma polyExpect_tilt_eq {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) (τ : ℝ) :
    polyExpect G R β K (cons4 L Ms) (fun U ↦ Real.exp (τ * sliceEnergy o U)) =
      ((tiltGram G Ms K R β o τ) ^ L).trace / ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  change (∫ U : Link4D (cons4 L Ms) → G,
      polyBoltzmann4D G R β K U * Real.exp (τ * sliceEnergy o U)
      ∂(linkHaar4D G (cons4 L Ms))) / polyPartition4D G R β K (cons4 L Ms) = _
  rw [poly_tilt_integral_eq_trace G R hβ L Ms ho hog τ,
    polyPartition4D_eq_trace_pow' G R hβ L Ms]

/-- The mean of the multiplier times `o` at one slice in the polynomial model. -/
lemma polyExpect_tilt_mul_eq {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) (τ : ℝ)
    (p : ZMod L) :
    polyExpect G R β K (cons4 L Ms)
        (fun U ↦ Real.exp (τ * sliceEnergy o U) * o (sliceAt p U)) =
      (tiltIns G Ms K R β o τ * (tiltGram G Ms K R β o τ) ^ (L - 1)).trace /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  change (∫ U : Link4D (cons4 L Ms) → G,
      polyBoltzmann4D G R β K U * (Real.exp (τ * sliceEnergy o U) * o (sliceAt p U))
      ∂(linkHaar4D G (cons4 L Ms))) / polyPartition4D G R β K (cons4 L Ms) = _
  rw [poly_tilt_integral_mul_eq_trace G R hβ L Ms ho hog τ p,
    polyPartition4D_eq_trace_pow' G R hβ L Ms]

/-! ### Wilson's weights with the slice energy -/

/-- The integral of Wilson's weight times a function is the partition function times the
    mean. -/
lemma integral_boltzmann_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (X : (Link4D N → G) → ℝ) :
    ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * X U ∂(linkHaar4D G N) =
      wilsonPartition4D G s β N * ymExpect4D G s β N X := by
  unfold ymExpect4D
  rw [mul_div_self_cancel (wilsonPartition4D_pos G hs β N).ne']

/-- The partition function of Wilson's action plus `τ E`. -/
lemma expZ_tilt_eq {s : G → ℝ} (hs : Continuous s) (β τ : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (E : (Link4D N → G) → ℝ) :
    expZ G (fun U ↦ wilsonAction4D s β U + τ * E U) =
      wilsonPartition4D G s β N * ymExpect4D G s β N (fun U ↦ Real.exp (τ * E U)) := by
  rw [← integral_boltzmann_mul G hs β]
  unfold expZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change Real.exp (wilsonAction4D s β U + τ * E U) =
    wilsonBoltzmann4D s β U * Real.exp (τ * E U)
  rw [Real.exp_add]
  rfl

/-- The mean under Wilson's action plus `τ E`, through Wilson's means. -/
lemma expMean_tilt_eq {s : G → ℝ} (hs : Continuous s) (β τ : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (E F : (Link4D N → G) → ℝ) :
    expMean G (fun U ↦ wilsonAction4D s β U + τ * E U) F =
      ymExpect4D G s β N (fun U ↦ Real.exp (τ * E U) * F U) /
        ymExpect4D G s β N (fun U ↦ Real.exp (τ * E U)) := by
  have hZ : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  have hnum : ∫ U : Link4D N → G,
      Real.exp (wilsonAction4D s β U + τ * E U) * F U ∂(linkHaar4D G N) =
      wilsonPartition4D G s β N *
        ymExpect4D G s β N (fun U ↦ Real.exp (τ * E U) * F U) := by
    rw [← integral_boltzmann_mul G hs β]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change Real.exp (wilsonAction4D s β U + τ * E U) * F U =
      wilsonBoltzmann4D s β U * (Real.exp (τ * E U) * F U)
    rw [Real.exp_add, mul_assoc]
    rfl
  change (∫ U : Link4D N → G, Real.exp (wilsonAction4D s β U + τ * E U) * F U
      ∂(linkHaar4D G N)) / expZ G (fun U ↦ wilsonAction4D s β U + τ * E U) = _
  rw [hnum, expZ_tilt_eq G hs β τ E, mul_div_mul_left _ _ hZ]

/-- The mean of a finite sum under an exponential weight. -/
lemma expMean_finsetSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S : (Link4D N → G) → ℝ}
    (hS : Continuous S) {ι : Type*} (I : Finset ι) (f : ι → (Link4D N → G) → ℝ)
    (hf : ∀ i ∈ I, Continuous (f i)) :
    expMean G S (fun V ↦ ∑ i ∈ I, f i V) = ∑ i ∈ I, expMean G S (f i) := by
  unfold expMean
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum I fun i hi ↦
    integrable_continuous_linkHaar4D G ((Real.continuous_exp.comp hS).mul (hf i hi))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- `exp (κ + E) W = exp κ exp (S + 1 E)`. -/
lemma exp_add_mul_boltzmann (s : G → ℝ) (β κ : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (E : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    Real.exp (κ + E U) * wilsonBoltzmann4D s β U =
      Real.exp κ * Real.exp (wilsonAction4D s β U + 1 * E U) := by
  unfold wilsonBoltzmann4D
  rw [Real.exp_add, Real.exp_add, one_mul]
  ring

/-- A weight below `exp (κ + E)` times Wilson's weight: its total is at most `exp κ` times the
    partition function of Wilson's action plus `E`. -/
lemma integral_le_exp_mul_expZ {s : G → ℝ} (hs : Continuous s) (β κ : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {P E : (Link4D N → G) → ℝ} (hPi : Integrable P (linkHaar4D G N))
    (hE : Continuous E)
    (hup : ∀ V, P V ≤ Real.exp (κ + E V) * wilsonBoltzmann4D s β V) :
    ∫ V, P V ∂(linkHaar4D G N) ≤
      Real.exp κ * expZ G (fun U ↦ wilsonAction4D s β U + 1 * E U) := by
  have hS : Continuous fun U : Link4D N → G ↦ wilsonAction4D s β U + 1 * E U :=
    (continuous_wilsonAction4D_tilt G hs β).add (continuous_const.mul hE)
  have hc : Continuous fun V : Link4D N → G ↦
      Real.exp κ * Real.exp (wilsonAction4D s β V + 1 * E V) :=
    continuous_const.mul (Real.continuous_exp.comp hS)
  have hmono := integral_mono hPi (integrable_continuous_linkHaar4D G hc)
    (fun V ↦ (hup V).trans (exp_add_mul_boltzmann G s β κ E V).le)
  rw [integral_const_mul] at hmono
  exact hmono

/-- A weight above `exp (κ + E)` times Wilson's weight: its total is at least `exp κ` times
    the partition function of Wilson's action plus `E`. -/
lemma exp_mul_expZ_le_integral {s : G → ℝ} (hs : Continuous s) (β κ : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {P E : (Link4D N → G) → ℝ} (hPi : Integrable P (linkHaar4D G N))
    (hE : Continuous E)
    (hlo : ∀ V, Real.exp (κ + E V) * wilsonBoltzmann4D s β V ≤ P V) :
    Real.exp κ * expZ G (fun U ↦ wilsonAction4D s β U + 1 * E U) ≤
      ∫ V, P V ∂(linkHaar4D G N) := by
  have hS : Continuous fun U : Link4D N → G ↦ wilsonAction4D s β U + 1 * E U :=
    (continuous_wilsonAction4D_tilt G hs β).add (continuous_const.mul hE)
  have hc : Continuous fun V : Link4D N → G ↦
      Real.exp κ * Real.exp (wilsonAction4D s β V + 1 * E V) :=
    continuous_const.mul (Real.continuous_exp.comp hS)
  have hmono := integral_mono (integrable_continuous_linkHaar4D G hc) hPi
    (fun V ↦ (exp_add_mul_boltzmann G s β κ E V).symm.le.trans (hlo V))
  rw [integral_const_mul] at hmono
  exact hmono

omit [T2Space G] [SecondCountableTopology G] in
/-- For `β ≥ 0` and a side `L ≥ 1` the comparison is twice the logarithm of the total of the
    half box less the logarithm of the total of the full box. -/
lemma swapDefect4D_eq_two_log_sub_log (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    swapDefect4D G s β L =
      2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D L)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold swapDefect4D
  rw [dite_eq_left hL, max_eq_left hβ]

/-- **The comparison of the circles `L` and `2L` of Wilson's theory with the slice energy
    `τ o` at every slice.** -/
def sliceTiltDefect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (o : (Link3D Ms → G) → ℝ) (τ : ℝ) : ℝ :=
  letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  2 * Real.log (expZ G (fun U : Link4D (cons4 L Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U)) -
    Real.log (expZ G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U))

omit [T2Space G] [SecondCountableTopology G] in
/-- At the tilt zero it is the comparison of Wilson's theory. -/
lemma sliceTiltDefect_zero {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (o : (Link3D Ms → G) → ℝ) :
    sliceTiltDefect G R β L Ms o 0 = exactAxis0Defect G R β L Ms := by
  unfold sliceTiltDefect exactAxis0Defect
  simp only [zero_mul, add_zero]
  rfl

/-- The exponential of the tilted comparison through Wilson's means of the multiplier. -/
lemma exp_sliceTiltDefect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L]
    [NeZero (2 * L)] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {o : (Link3D Ms → G) → ℝ}
    (ho : Continuous o) (τ : ℝ) :
    Real.exp (sliceTiltDefect G R β L Ms o τ) =
      Real.exp (exactAxis0Defect G R β L Ms) *
        (ymExpect4D G (charPlaq G R) β (cons4 L Ms)
            (fun U ↦ Real.exp (τ * sliceEnergy o U)) ^ 2 /
          ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
            (fun U ↦ Real.exp (τ * sliceEnergy o U))) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hZ1 := wilsonPartition4D_pos G hs β (cons4 L Ms)
  have hZ2 := wilsonPartition4D_pos G hs β (cons4 (2 * L) Ms)
  have hA1 : 0 < ymExpect4D G (charPlaq G R) β (cons4 L Ms)
      (fun U ↦ Real.exp (τ * sliceEnergy o U)) :=
    ymExpect4D_pos_of_pos hs β (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sliceEnergy ho))) fun U ↦ Real.exp_pos _
  have hA2 : 0 < ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
      (fun U ↦ Real.exp (τ * sliceEnergy o U)) :=
    ymExpect4D_pos_of_pos hs β (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sliceEnergy ho))) fun U ↦ Real.exp_pos _
  have e2 : ∀ x : ℝ, 0 < x → Real.exp (2 * Real.log x) = x ^ 2 := fun x hx ↦ by
    rw [two_mul, Real.exp_add, Real.exp_log hx, sq]
  unfold sliceTiltDefect exactAxis0Defect
  rw [expZ_tilt_eq G hs β τ, expZ_tilt_eq G hs β τ, Real.exp_sub, Real.exp_sub,
    e2 _ (mul_pos hZ1 hA1), e2 _ hZ1, Real.exp_log (mul_pos hZ2 hA2), Real.exp_log hZ2,
    mul_pow, div_mul_div_comm]

/-- **The derivative of the tilted comparison**: twice the tilted mean of the energy of the
    circle `L` less the tilted mean of the energy of the circle `2L`. -/
theorem hasDerivAt_sliceTiltDefect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ)
    [NeZero L] [NeZero (2 * L)] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o) (τ : ℝ) :
    HasDerivAt (sliceTiltDefect G R β L Ms o)
      (2 * expMean G (fun U : Link4D (cons4 L Ms) → G ↦
            wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (sliceEnergy o) -
        expMean G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
            wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (sliceEnergy o)) τ := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h1 := hasDerivAt_log_expZ_tilt G (N := cons4 L Ms)
    (continuous_wilsonAction4D_tilt G hs β) (continuous_sliceEnergy ho) τ
  have h2 := hasDerivAt_log_expZ_tilt G (N := cons4 (2 * L) Ms)
    (continuous_wilsonAction4D_tilt G hs β) (continuous_sliceEnergy ho) τ
  exact (h1.const_mul 2).sub h2

/-- **The shift of the mean of the slice function at every tilt.** For a continuous
    gauge-invariant function of one time slice with `0 ≤ o ≤ c`, every `β ≥ 0`, every spatial
    box, every even `L` and every real `τ`: under Wilson's weights with the energy `τ o` added
    at every slice, the means of `o` at a slice of the circle `2L` and at a slice of the
    circle `L` differ by at most `c (exp D(τ) - 1)`, `D(τ)` the comparison of the two circles
    of the tilted theory. -/
theorem tilted_slice_shift_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    (hL : 2 * h = L) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) (τ : ℝ)
    (p : ZMod (2 * L)) (q : ZMod L) :
    |expMean G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
          wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U)
          (fun U ↦ o (sliceAt p U)) -
        expMean G (fun U : Link4D (cons4 L Ms) → G ↦
          wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U)
          (fun U ↦ o (sliceAt q U))| ≤
      c * (Real.exp (sliceTiltDefect G R β L Ms o τ) - 1) := by
  classical
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hLpos : 0 < L := NeZero.pos L
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  subst hL
  have hEH : Continuous fun U : Link4D (cons4 (2 * (j + 1)) Ms) → G ↦
      Real.exp (τ * sliceEnergy o U) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sliceEnergy ho))
  have hEF : Continuous fun U : Link4D (cons4 (2 * (2 * (j + 1))) Ms) → G ↦
      Real.exp (τ * sliceEnergy o U) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sliceEnergy ho))
  have hOH : Continuous fun U : Link4D (cons4 (2 * (j + 1)) Ms) → G ↦
      Real.exp (τ * sliceEnergy o U) * o (sliceAt q U) :=
    hEH.mul (ho.comp (continuous_sliceAt q))
  have hOF : Continuous fun U : Link4D (cons4 (2 * (2 * (j + 1))) Ms) → G ↦
      Real.exp (τ * sliceEnergy o U) * o (sliceAt p U) :=
    hEF.mul (ho.comp (continuous_sliceAt p))
  obtain ⟨B1, hB1⟩ := isCompact_univ.exists_bound_of_continuousOn hEH.continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_univ.exists_bound_of_continuousOn hEF.continuousOn
  obtain ⟨B3, hB3⟩ := isCompact_univ.exists_bound_of_continuousOn hOH.continuousOn
  obtain ⟨B4, hB4⟩ := isCompact_univ.exists_bound_of_continuousOn hOF.continuousOn
  have t1 := tendsto_polyExpect G R hβ (cons4 (2 * (j + 1)) Ms) hEH fun U ↦ by
    have h1 := hB1 U (Set.mem_univ U)
    rwa [Real.norm_eq_abs] at h1
  have t2 := tendsto_polyExpect G R hβ (cons4 (2 * (2 * (j + 1))) Ms) hEF fun U ↦ by
    have h1 := hB2 U (Set.mem_univ U)
    rwa [Real.norm_eq_abs] at h1
  have t3 := tendsto_polyExpect G R hβ (cons4 (2 * (j + 1)) Ms) hOH fun U ↦ by
    have h1 := hB3 U (Set.mem_univ U)
    rwa [Real.norm_eq_abs] at h1
  have t4 := tendsto_polyExpect G R hβ (cons4 (2 * (2 * (j + 1))) Ms) hOF fun U ↦ by
    have h1 := hB4 U (Set.mem_univ U)
    rwa [Real.norm_eq_abs] at h1
  have tF := tendsto_trace_sq_div_trace_double G R hβ Ms (2 * (j + 1))
  have hAH : 0 < ymExpect4D G (charPlaq G R) β (cons4 (2 * (j + 1)) Ms)
      (fun U ↦ Real.exp (τ * sliceEnergy o U)) :=
    ymExpect4D_pos_of_pos hs β hEH fun U ↦ Real.exp_pos _
  have hAF : 0 < ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * (j + 1))) Ms)
      (fun U ↦ Real.exp (τ * sliceEnergy o U)) :=
    ymExpect4D_pos_of_pos hs β hEF fun U ↦ Real.exp_pos _
  -- the statement at every degree of the polynomial model
  have hK : ∀ K : ℕ,
      |polyExpect G R β K (cons4 (2 * (2 * (j + 1))) Ms)
            (fun U ↦ Real.exp (τ * sliceEnergy o U) * o (sliceAt p U)) /
          polyExpect G R β K (cons4 (2 * (2 * (j + 1))) Ms)
            (fun U ↦ Real.exp (τ * sliceEnergy o U)) -
        polyExpect G R β K (cons4 (2 * (j + 1)) Ms)
            (fun U ↦ Real.exp (τ * sliceEnergy o U) * o (sliceAt q U)) /
          polyExpect G R β K (cons4 (2 * (j + 1)) Ms)
            (fun U ↦ Real.exp (τ * sliceEnergy o U))| ≤
        c * (((gramSlice G Ms R β (K := K)) ^ (2 * (j + 1))).trace ^ 2 /
              ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * (j + 1)))).trace *
            (polyExpect G R β K (cons4 (2 * (j + 1)) Ms)
                (fun U ↦ Real.exp (τ * sliceEnergy o U)) ^ 2 /
              polyExpect G R β K (cons4 (2 * (2 * (j + 1))) Ms)
                (fun U ↦ Real.exp (τ * sliceEnergy o U))) - 1) := by
    intro K
    rw [polyExpect_tilt_mul_eq G R hβ (2 * (2 * (j + 1))) Ms ho hog τ p,
      polyExpect_tilt_eq G R hβ (2 * (2 * (j + 1))) Ms ho hog τ,
      polyExpect_tilt_mul_eq G R hβ (2 * (j + 1)) Ms ho hog τ q,
      polyExpect_tilt_eq G R hβ (2 * (j + 1)) Ms ho hog τ]
    have hzH : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (j + 1))).trace := by
      rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (j + 1)) Ms]
      exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
    have hzF : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * (j + 1)))).trace := by
      rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (2 * (j + 1))) Ms]
      exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
    have haH := tiltGram_pow_trace_pos G R hβ (2 * (j + 1)) Ms ho hog τ (K := K)
    have haF := tiltGram_pow_trace_pos G R hβ (2 * (2 * (j + 1))) Ms ho hog τ (K := K)
    refine abs_ratio_shift_le_of hzH hzF haH haF ?_
    have e1 : 2 * (2 * (j + 1)) - 1 = 4 * j + 3 := by omega
    have e2 : 2 * (2 * (j + 1)) = 4 * j + 4 := by omega
    have e3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have e4 : 2 * (j + 1) = 2 * j + 2 := by omega
    have hz2 : 0 < ((tiltGram G Ms K R β o τ) ^ (2 * j + 2)).trace := by
      rw [← e4]
      exact haH
    have hz4 : 0 < ((tiltGram G Ms K R β o τ) ^ (4 * j + 4)).trace := by
      rw [← e2]
      exact haF
    rw [e1, e2, e3, e4]
    exact abs_trace_shift_le (tiltGram_posSemidef G Ms K R β ho τ)
      (tiltIns_posSemidef G Ms K R β ho ho0 τ)
      (smul_tiltGram_sub_tiltIns_posSemidef G Ms K R β ho hoc τ) j hz2 hz4
  -- the limit
  rw [expMean_tilt_eq G hs β τ (N := cons4 (2 * (2 * (j + 1))) Ms) (sliceEnergy o)
      (fun U ↦ o (sliceAt p U)),
    expMean_tilt_eq G hs β τ (N := cons4 (2 * (j + 1)) Ms) (sliceEnergy o)
      (fun U ↦ o (sliceAt q U)),
    exp_sliceTiltDefect G R β (2 * (j + 1)) Ms ho τ]
  exact le_of_tendsto_of_tendsto' (((t4.div t2 hAF.ne').sub (t3.div t1 hAH.ne')).abs)
    (((tF.mul ((t1.pow 2).div t2 hAF.ne')).sub_const 1).const_mul c) hK

/-- **The slope of the comparison along the tilt.** `|D'(τ)| ≤ 2 L c (exp D(τ) - 1)`. -/
theorem abs_sliceTiltSlope_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    (hL : 2 * h = L) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) (τ : ℝ) :
    |2 * expMean G (fun U : Link4D (cons4 L Ms) → G ↦
            wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (sliceEnergy o) -
        expMean G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
            wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (sliceEnergy o)| ≤
      2 * (L : ℝ) * c * (Real.exp (sliceTiltDefect G R β L Ms o τ) - 1) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hSH : Continuous fun U : Link4D (cons4 L Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U :=
    (continuous_wilsonAction4D_tilt G hs β).add
      (continuous_const.mul (continuous_sliceEnergy ho))
  have hSF : Continuous fun U : Link4D (cons4 (2 * L) Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U :=
    (continuous_wilsonAction4D_tilt G hs β).add
      (continuous_const.mul (continuous_sliceEnergy ho))
  have hEH : expMean G (fun U : Link4D (cons4 L Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (sliceEnergy o) =
      ∑ t : ZMod L, expMean G (fun U : Link4D (cons4 L Ms) → G ↦
        wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U)
        (fun U ↦ o (sliceAt t U)) :=
    expMean_finsetSum G hSH Finset.univ (fun t U ↦ o (sliceAt t U))
      fun t _ ↦ ho.comp (continuous_sliceAt t)
  have hEF : expMean G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (sliceEnergy o) =
      ∑ t : ZMod (2 * L), expMean G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
        wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U)
        (fun U ↦ o (sliceAt t U)) :=
    expMean_finsetSum G hSF Finset.univ (fun t U ↦ o (sliceAt t U))
      fun t _ ↦ ho.comp (continuous_sliceAt t)
  rw [hEH, hEF]
  have hsum := abs_two_mul_sum_sub_sum_le
    (fun t : ZMod L ↦ expMean G (fun U : Link4D (cons4 L Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (fun U ↦ o (sliceAt t U)))
    (fun t : ZMod (2 * L) ↦ expMean G (fun U : Link4D (cons4 (2 * L) Ms) → G ↦
      wilsonAction4D (charPlaq G R) β U + τ * sliceEnergy o U) (fun U ↦ o (sliceAt t U)))
    (fun p q ↦ tilted_slice_shift_abs_le G R hβ Ms h L hL ho hog ho0 hoc τ p q)
  calc _ ≤ 2 * (L : ℝ) * (c * (Real.exp (sliceTiltDefect G R β L Ms o τ) - 1)) := hsum
    _ = 2 * (L : ℝ) * c * (Real.exp (sliceTiltDefect G R β L Ms o τ) - 1) := by ring

/-- **The multiplicative law, from above.** For `T ≥ 0`:
    `1 - exp (-D(T)) ≤ (1 - exp (-D(0))) exp (2 L c T)`, `D(0)` the comparison of Wilson's
    theory. -/
theorem one_sub_exp_neg_sliceTiltDefect_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    (hL : 2 * h = L) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) {T : ℝ} (hT : 0 ≤ T) :
    1 - Real.exp (-sliceTiltDefect G R β L Ms o T) ≤
      (1 - Real.exp (-exactAxis0Defect G R β L Ms)) * Real.exp (2 * (L : ℝ) * c * T) := by
  have hlaw := one_sub_exp_neg_le_mul_exp_of_deriv_le (K := 2 * (L : ℝ) * c) hT
    (fun t ↦ hasDerivAt_sliceTiltDefect G R β L Ms ho t)
    (fun t _ ↦ (le_abs_self _).trans
      (abs_sliceTiltSlope_le G R hβ Ms h L hL ho hog ho0 hoc t))
  rwa [sliceTiltDefect_zero] at hlaw

/-- **The multiplicative law, from below.** For `T ≥ 0`:
    `(1 - exp (-D(0))) exp (-(2 L c T)) ≤ 1 - exp (-D(T))`. -/
theorem mul_exp_neg_le_one_sub_exp_neg_sliceTiltDefect {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L]
    [NeZero (2 * L)] (hL : 2 * h = L) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) {T : ℝ} (hT : 0 ≤ T) :
    (1 - Real.exp (-exactAxis0Defect G R β L Ms)) * Real.exp (-(2 * (L : ℝ) * c * T)) ≤
      1 - Real.exp (-sliceTiltDefect G R β L Ms o T) := by
  have hlaw := mul_exp_neg_le_one_sub_exp_neg_of_le_deriv (K := 2 * (L : ℝ) * c) hT
    (fun t ↦ hasDerivAt_sliceTiltDefect G R β L Ms ho t)
    (fun t _ ↦ (neg_le_of_abs_le
      (abs_sliceTiltSlope_le G R hβ Ms h L hL ho hog ho0 hoc t)))
  rwa [sliceTiltDefect_zero] at hlaw

/-! ## Part 4. The step of the comparison from two bounds by one slice energy -/

/-- **The step from two bounds of the coarse weights by one slice energy.** At the even side
    `2N`, on the boxes `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`: let `P_h`, `P_f`
    have the totals of the two boxes of the side `4N` at `y'`, and let `E` be the sum of a
    continuous function `o` of one time slice over every slice of each box, with
    `P_h ≤ exp (κ_h + E) W` and `exp (κ_f + E) W ≤ P_f` at every configuration, `W` Wilson's
    weight at `y`. Then the comparison of the side `4N` at `y'` is at most `2 κ_h - κ_f` plus
    the comparison of Wilson's theory at `y` with the energy `E` added. -/
theorem comparison_step_le_of_slice_potential {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {o : (Link3D (slice4 N) → G) → ℝ} (ho : Continuous o) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤
      Real.exp (κh + sliceEnergy o V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + sliceEnergy o V) * wilsonBoltzmann4D (charPlaq G R) y V ≤
      Pf V) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      2 * κh - κf + sliceTiltDefect G R y (2 * N) (slice4 N) o 1 := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have e1 := swapDefect4D_eq_two_log_sub_log G (charPlaq G R) hy' (2 * (2 * N))
  rw [← hIh, ← hIf] at e1
  have hPh : 0 < ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) := by
    rw [hIh]
    exact wilsonPartition4D_pos G hs y' _
  have hPf : 0 < ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) := by
    rw [hIf]
    exact wilsonPartition4D_pos G hs y' _
  have hEh : Continuous (sliceEnergy (L := 2 * N) o) := continuous_sliceEnergy ho
  have hEf : Continuous (sliceEnergy (L := 2 * (2 * N)) o) := continuous_sliceEnergy ho
  have hIH : 0 < expZ G (fun U : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      wilsonAction4D (charPlaq G R) y U + 1 * sliceEnergy o U) :=
    expZ_pos G ((continuous_wilsonAction4D_tilt G hs y).add (continuous_const.mul hEh))
  have hIF : 0 < expZ G (fun U : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      wilsonAction4D (charPlaq G R) y U + 1 * sliceEnergy o U) :=
    expZ_pos G ((continuous_wilsonAction4D_tilt G hs y).add (continuous_const.mul hEf))
  have hupI := integral_le_exp_mul_expZ G hs y κh (integrable_of_integral_pos hPh) hEh hup
  have hloI := exp_mul_expZ_le_integral G hs y κf (integrable_of_integral_pos hPf) hEf hlo
  have hL1 := log_le_add_log_of_le_exp_mul hPh hIH hupI
  have hL2 := add_log_le_log_of_exp_mul_le hIF hloI
  have hD : sliceTiltDefect G R y (2 * N) (slice4 N) o 1 =
      2 * Real.log (expZ G (fun U : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
        wilsonAction4D (charPlaq G R) y U + 1 * sliceEnergy o U)) -
      Real.log (expZ G (fun U : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
        wilsonAction4D (charPlaq G R) y U + 1 * sliceEnergy o U)) := rfl
  rw [e1, hD]
  linarith

/-- **The multiplicative form of the step.** With the hypotheses of the step and `0 ≤ o ≤ c`,
    `o` gauge invariant: `1 - exp (-(A(y'; 4N) - (2 κ_h - κ_f)))` is at most
    `(1 - exp (-A(y; 2N))) exp (2 (2N) c)`. No second-order term of the energy enters. -/
theorem comparison_step_mul_law_of_slice_potential {d : ℕ} (R : ContUnitaryRep G d)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))]
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {o : (Link3D (slice4 N) → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤
      Real.exp (κh + sliceEnergy o V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + sliceEnergy o V) * wilsonBoltzmann4D (charPlaq G R) y V ≤
      Pf V) :
    1 - Real.exp (-(swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) - (2 * κh - κf))) ≤
      (1 - Real.exp (-swapDefect4D G (charPlaq G R) y (2 * N))) *
        Real.exp (2 * ((2 * N : ℕ) : ℝ) * c) := by
  have h1 := comparison_step_le_of_slice_potential G R hy' N hIh hIf ho hup hlo
  have h2 := one_sub_exp_neg_sliceTiltDefect_le G R hy (slice4 N) N (2 * N) rfl ho hog ho0 hoc
    (T := 1) zero_le_one
  rw [← (kernel_box_facts G R hy N).1, mul_one] at h2
  have h3 : Real.exp (-sliceTiltDefect G R y (2 * N) (slice4 N) o 1) ≤
      Real.exp (-(swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) - (2 * κh - κf))) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **The step at a cold box.** With the hypotheses of the multiplicative form: if the
    comparison of the side `2N` at `y` is at most `a` and `a exp (2 (2N) c) ≤ 1/2`, then the
    comparison of the side `4N` at `y'` is at most `2 κ_h - κ_f + 2 a exp (2 (2N) c)`. -/
theorem comparison_step_le_of_slice_potential_of_cold {d : ℕ} (R : ContUnitaryRep G d)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))]
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {o : (Link3D (slice4 N) → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤
      Real.exp (κh + sliceEnergy o V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + sliceEnergy o V) * wilsonBoltzmann4D (charPlaq G R) y V ≤
      Pf V) {a : ℝ}
    (hcold : swapDefect4D G (charPlaq G R) y (2 * N) ≤ a) (ha0 : 0 ≤ a)
    (hw : a * Real.exp (2 * ((2 * N : ℕ) : ℝ) * c) ≤ 1 / 2) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      2 * κh - κf + 2 * (a * Real.exp (2 * ((2 * N : ℕ) : ℝ) * c)) := by
  have hlaw := comparison_step_mul_law_of_slice_potential G R hy hy' N hIh hIf ho hog ho0 hoc
    hup hlo
  have hE : 0 < Real.exp (2 * ((2 * N : ℕ) : ℝ) * c) := Real.exp_pos _
  have h1 : 1 - Real.exp (-swapDefect4D G (charPlaq G R) y (2 * N)) ≤ a := by
    have h10 := Real.add_one_le_exp (-swapDefect4D G (charPlaq G R) y (2 * N))
    linarith
  have h2 : (1 - Real.exp (-swapDefect4D G (charPlaq G R) y (2 * N))) *
      Real.exp (2 * ((2 * N : ℕ) : ℝ) * c) ≤ a * Real.exp (2 * ((2 * N : ℕ) : ℝ) * c) :=
    mul_le_mul_of_nonneg_right h1 hE.le
  have h3 := le_two_mul_of_one_sub_exp_neg_le (mul_nonneg ha0 hE.le) hw (hlaw.trans h2)
  linarith

end Model

/-! ## Part 5. The gap -/

section Walk

open Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from a hot coarse weight between two exponentials of one slice energy.** Let
    `(G, L)` be a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a
    spacing and `Δ > 0` a shift. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, functions `P_h`, `P_f` on the half box and the full box of the
    side `2 N` with the totals of the two boxes of the side `4 N` at `β_f`, a continuous
    gauge-invariant function `o` of one time slice with `0 ≤ o ≤ c`, and constants `κ_h`,
    `κ_f` with

    `P_h ≤ exp (κ_h + E) W`,  `exp (κ_f + E) W ≤ P_f`

    at every configuration, `E` the sum of `o` over every slice of the box and `W` Wilson's
    weight at `β_c`, and

    `(68 / 490000) exp (2 (2N) c) ≤ 1 / 2`,
    `2 κ_h - κ_f + 2 (68 / 490000) exp (2 (2N) c) ≤ 1 / 45`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. No mean and no variance of the energy enters the budget. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slice_potential
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ)
          (Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ)
          (o : (Link3D (slice4 N) → G) → ℝ) (c κh κf : ℝ),
          (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
            wilsonPartition4D G (charPlaq G L.carrier.rep) β_f
              (boxHalf4D (2 * (2 * N)))) ∧
          (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
            wilsonPartition4D G (charPlaq G L.carrier.rep) β_f
              (boxFull4D (2 * (2 * N)))) ∧
          Continuous o ∧
          (∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G),
            o (gauge3D g V) = o V) ∧
          (∀ V, 0 ≤ o V) ∧ (∀ V, o V ≤ c) ∧
          (∀ V, Ph V ≤ Real.exp (κh + sliceEnergy o V) *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β_c V) ∧
          (∀ V, Real.exp (κf + sliceEnergy o V) *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β_c V ≤ Pf V) ∧
          68 / 490000 * Real.exp (2 * ((2 * N : ℕ) : ℝ) * c) ≤ 1 / 2 ∧
          2 * κh - κf + 2 * (68 / 490000 * Real.exp (2 * ((2 * N : ℕ) : ℝ) * c)) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_doubled_step_below L hΔ ?_
    intro β_f N hN hβ
    have iN : NeZero N := ⟨by omega⟩
    have i2 : NeZero (2 * N) := ⟨by omega⟩
    have i4 : NeZero (2 * (2 * N)) := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Ph, Pf, o, c, κh, κf, hIh, hIf, ho, hog, ho0, hoc, hup, hlo, hw,
      hbud⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hw' := comparison_step_le_of_slice_potential_of_cold G L.carrier.rep h1 hy' N hIh hIf
      ho hog ho0 hoc hup hlo hcold (by norm_num) hw
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The same at a depth that is a function of the side.** Let `(G, L)` be a compact connected
    simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing, `Δ > 0` a shift and `J` any
    function of the side. Suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and
    every side `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`, there are a colder coupling `β_c` of
    `[0, β_f - Δ]`, functions `P_h`, `P_f` on the half box and the full box of the side `2 K`
    with the totals of the two boxes of the side `4 K` at `β_f`, a continuous gauge-invariant
    function `o` of one time slice with `0 ≤ o ≤ c`, and constants `κ_h`, `κ_f` with

    `P_h ≤ exp (κ_h + E) W`,  `exp (κ_f + E) W ≤ P_f`

    at every configuration, `E` the sum of `o` over every slice of the box and `W` Wilson's
    weight at `β_c`, and, with `b = deepBar (J N + 1) = (68 / 700) ^ (2 ^ (J N + 1)) / 68`,

    `b exp (2 (2K) c) ≤ 1 / 2`,  `2 κ_h - κ_f + 2 b exp (2 (2K) c) ≤ 1 / 45`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. The first condition holds when
    `2 (2K) c ≤ 2 ^ (J N + 1) log (700 / 68) + log 34`: the supremum `c` of the slice function
    may be of the order of `1 / N` at every depth. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slice_potential_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] (J : ℕ → ℕ)
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N K : ℕ) [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))],
      32 * 13728 ≤ N → K = 2 ^ J N * N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ)
          (Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ)
          (o : (Link3D (slice4 K) → G) → ℝ) (c κh κf : ℝ),
          (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
            wilsonPartition4D G (charPlaq G L.carrier.rep) β_f
              (boxHalf4D (2 * (2 * K)))) ∧
          (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
            wilsonPartition4D G (charPlaq G L.carrier.rep) β_f
              (boxFull4D (2 * (2 * K)))) ∧
          Continuous o ∧
          (∀ (g : Site3D (slice4 K) → G) (V : Link3D (slice4 K) → G),
            o (gauge3D g V) = o V) ∧
          (∀ V, 0 ≤ o V) ∧ (∀ V, o V ≤ c) ∧
          (∀ V, Ph V ≤ Real.exp (κh + sliceEnergy o V) *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β_c V) ∧
          (∀ V, Real.exp (κf + sliceEnergy o V) *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β_c V ≤ Pf V) ∧
          deepBar (J N + 1) * Real.exp (2 * ((2 * K : ℕ) : ℝ) * c) ≤ 1 / 2 ∧
          2 * κh - κf + 2 * (deepBar (J N + 1) * Real.exp (2 * ((2 * K : ℕ) : ℝ) * c)) ≤
            1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_deep_step_below L J hΔ ?_
    intro β_f N hN hβ
    have hKpos : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
    have iK : NeZero (2 ^ J N * N) := ⟨hKpos.ne'⟩
    have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨mul_ne_zero two_ne_zero hKpos.ne'⟩
    have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
      ⟨mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hKpos.ne')⟩
    obtain ⟨β_c, h1, h2, Ph, Pf, o, c, κh, κf, hIh, hIf, ho, hog, ho0, hoc, hup, hlo, hw,
      hbud⟩ := hstep β_f N (2 ^ J N * N) hN rfl hβ
    refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hw' := comparison_step_le_of_slice_potential_of_cold G L.carrier.rep h1 hy'
      (2 ^ J N * N) hIh hIf ho hog ho0 hoc hup hlo hcold (deepBar_pos _).le hw
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Walk

end

end Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D
