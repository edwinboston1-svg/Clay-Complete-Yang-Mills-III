/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

/-!
# The curvature of the comparison from below at an even half side, and its absolute value

`CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D` bounds the curvature of the
comparison of the side `2N` from above by the reading of the box of the side `N`. Here it is
bounded from below by the same number at an even `N`, so that its absolute value has that bound.

* `sq_layMean_le_layPair`: on a circle `L = 2 (b + 2 + c)` the covariance of the two mirror
  layers `2b + 2` steps apart is nonnegative: `layMean ^ 2 ≤ layPair (2b + 2)`.
* `neg_le_sq_mul_defectCurvature_of_le`: at `β > 0` and an even side `N ≥ 4`, where the box of
  the side `N` reads at most `r ≤ 1/86`,
  `-(4 N (44 N + 35) C ^ 2 (86 r) ^ ((N - 4) / N)) ≤ β ^ 2 A''(β; 2N)`, with `C` the bound of a
  layer of the slice `slice4 N`.
* `abs_sq_mul_defectCurvature_le_of_le`, `abs_defectCurvature_le_of_le`: with the bound from
  above, `|A''(β; 2N)| ≤ 589824 N ^ 7 (44 N + 35) (2d + 1) ^ 2 (86 r) ^ ((N - 4) / N)`.
* `abs_defectSlope_sub_le_of_le`: on a stretch `[β₁, β₂]` of couplings, `β₁ > 0`, on which the
  box of the side `N` reads at most `r`, the slope of the comparison of the side `2N` moves by
  at most that bound times `β₂ - β₁`.
* `abs_readCurv_zero_le_of_le`: the same bound, times `b ^ 2`, for the absolute value of the
  curvature of the read tilt at tilt zero with the coarse side `2N` and the colder coupling
  `b > 0`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.SlabPolynomialCluster4D
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.Klitys (plaqSum continuous_plaqSum defectSlope defectCurvature actionVariance)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D (q0_4d_le_mul)
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
  (exp_fortythree_mul_sub_one_le)

noncomputable section

/-! ## Part 1. Two mirror layers at an even distance -/

section Pairs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- **The covariance of two mirror layers at an even distance is nonnegative.** On a circle
    `L = 2 (b + 2 + c)`, at `β ≥ 0`: the square of the mean of a layer is at most the mean of
    the product of two layers `2b + 2` steps apart. -/
theorem sq_layMean_le_layPair {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (b c L : ℕ) [NeZero L] (hL : 2 * (b + 2 + c) = L) :
    layMean G R β L Ms ^ 2 ≤ layPair G R β L Ms ((2 * b + 2 : ℕ) : ZMod L) := by
  have h := wilson_reflected_cov_nonneg G R hβ Ms laySlab layCoef 1 laySlab_length b c L
    (by omega)
  rw [meanE_laySlab G R β ((1 + 1) + 2 * b + 2 * c) (by omega),
    pairE_laySlab G R β (2 * b) (2 * c) (by omega)] at h
  exact h

end Pairs

/-! ## Part 2. The curvature from below -/

section Curvature

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CURVATURE OF THE COMPARISON FROM BELOW.** At a coupling `β > 0` and an even side
    `N ≥ 4`, where the box of the side `N` reads at most `r ≤ 1/86`: with `C` the bound of a
    layer of the slice `slice4 N`,

    `-(4 N (44 N + 35) C ^ 2 (86 r) ^ ((N - 4) / N)) ≤ β ^ 2 A''(β; 2N)`. -/
theorem neg_le_sq_mul_defectCurvature_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N)
    (hNe : Even N) {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    -(4 * (N : ℝ) * (44 * (N : ℝ) + 35) * layC β d (slice4 N) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ))) ≤
      β ^ 2 * defectCurvature (charPlaq G R) β (2 * N) := by
  have hβ0 : 0 ≤ β := hβ.le
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr40 : r ≤ 1 / 40 := hr86.trans (by norm_num)
  -- the readings of the box of the side `N`
  have hA0' : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  have hr0 : 0 ≤ r := hA0'.trans hr
  obtain ⟨hq1, hq0⟩ := q0_4d_le_mul hA0' (hr.trans hr40)
  have hlog : (11 : ℝ) * swapDefect4D G (charPlaq G R) β N ≤ Real.log 2 := by
    have := SwapDefectChain.two_fifths_lt_log_two
    linarith
  have hE : exactAxis0Defect G R β N (slice4 N) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
    (kernel_box_facts G R hβ0 N).2.2 (hq1.trans hlog)
  have hE0 : 0 ≤ exactAxis0Defect G R β N (slice4 N) := (kernel_box_facts G R hβ0 N).2.1
  have hE43 : exactAxis0Defect G R β N (slice4 N) ≤ 43 * r := by linarith
  have hlt : exactAxis0Defect G R β N (slice4 N) < Real.log 2 := by
    have h2 := Real.log_two_gt_d9
    have h3 : (43 : ℝ) * r ≤ 1 / 2 := by linarith
    norm_num at h2
    linarith
  -- the four numbers of the bound
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1 :=
    ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hηdef]
    have := Real.add_one_le_exp (exactAxis0Defect G R β N (slice4 N))
    linarith
  have hη : η ≤ 86 * r := by
    rw [hηdef]
    have h1 := Real.exp_le_exp.mpr hE43
    have h2 := exp_fortythree_mul_sub_one_le hr0 hr86
    linarith
  have hx0 : (0 : ℝ) ≤ 86 * r := by positivity
  have hx1 : 86 * r ≤ 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = Real.exp (43 * r) - 1 := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hεdef]
    have := Real.add_one_le_exp (43 * r)
    linarith
  have hε : ε ≤ 86 * r := by
    rw [hεdef]
    exact exp_fortythree_mul_sub_one_le hr0 hr86
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := ⟨_, rfl⟩
  have he0 : (0 : ℝ) ≤ ((N : ℝ) - 4) / (N : ℝ) := div_nonneg (by linarith) hNr.le
  have he1 : ((N : ℝ) - 4) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNr]
    linarith
  have hxρ : 86 * r ≤ ρ := by
    rw [hρdef]
    have h := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 he0 he1
    rwa [Real.rpow_one] at h
  have hρ0 : 0 ≤ ρ := hx0.trans hxρ
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = layC β d (slice4 N) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact layC_nonneg hβ0 d
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  rw [← hCdef, ← hρdef]
  -- the means and the covariances of the layers on the two circles
  obtain ⟨μh, hμh⟩ : ∃ μh : ℝ, μh = layMean G R β (2 * N) (slice4 N) := ⟨_, rfl⟩
  obtain ⟨μf, hμf⟩ : ∃ μf : ℝ, μf = layMean G R β (2 * (2 * N)) (slice4 N) := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ℕ → ℝ, ∀ i, ch i =
      layPair G R β (2 * N) (slice4 N) ((i : ℕ) : ZMod (2 * N)) - μh ^ 2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℝ, ∀ i, cf i =
      layPair G R β (2 * (2 * N)) (slice4 N) ((i : ℕ) : ZMod (2 * (2 * N))) - μf ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hμh0 := layMean_bounds G R hβ0 (2 * N) (Ms := slice4 N)
  have hμf0 := layMean_bounds G R hβ0 (2 * (2 * N)) (Ms := slice4 N)
  rw [← hμh, ← hCdef] at hμh0
  rw [← hμf, ← hCdef] at hμf0
  have hmean : |μf - μh| ≤ 3 * (C * ε) := by
    rw [hμf, hμh, hCdef, hεdef]
    exact box_layMean_shift G R hβ0 N hr hr40
  have hmeansq : |μf ^ 2 - μh ^ 2| ≤ 6 * C ^ 2 * ε := by
    have h1 := abs_le.mp hmean
    have t2 : 0 ≤ C * ε * (2 * C - (μf + μh)) :=
      mul_nonneg (mul_nonneg hC0 hε0) (by linarith [hμf0.2, hμh0.2])
    rw [abs_le]
    constructor
    · have t1 : 0 ≤ (3 * (C * ε) + (μf - μh)) * (μf + μh) :=
        mul_nonneg (by linarith [h1.1]) (by linarith [hμf0.1, hμh0.1])
      nlinarith only [t1, t2]
    · have t1 : 0 ≤ (3 * (C * ε) - (μf - μh)) * (μf + μh) :=
        mul_nonneg (by linarith [h1.2]) (by linarith [hμf0.1, hμh0.1])
      nlinarith only [t1, t2]
  -- two layers near each other
  have hnear : ∀ g : ℕ, g + 1 ≤ N → |ch g - cf g| ≤ 9 * C ^ 2 * ε := by
    intro g hg
    have h := abs_le.mp (box_layPair_shift G R hβ0 N hr hr40 g hg)
    rw [← hCdef, ← hεdef] at h
    have hm := abs_le.mp hmeansq
    rw [hch g, hcf g, abs_le]
    constructor
    · linarith only [h.2, hm.1]
    · linarith only [h.1, hm.2]
  -- two layers far from each other on the full circle
  have hfar : ∀ i : ℕ, 2 ≤ i → N ≤ i + 2 → i + 1 ≤ 3 * N → |cf i| ≤ 13 * C ^ 2 * ρ := by
    intro i hi2 hiN hi3
    have key := layPair_cluster G R hβ0 N (2 * (2 * N)) (Ms := slice4 N) hE0 hlt (i - 2)
      (4 * N - 2 - i) (by omega) (by omega)
    rw [show i - 2 + 2 = i by omega, ← hμf, ← hCdef, ← hηdef] at key
    have hp1 : η ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ)) ≤ ρ := by
      have ha : (0 : ℝ) ≤ ((i - 2 : ℕ) : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNr.le
      have hb : ((N : ℝ) - 4) / (N : ℝ) ≤ ((i - 2 : ℕ) : ℝ) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNr.le
        have : (N : ℝ) ≤ ((i - 2 : ℕ) : ℝ) + 4 := by
          exact_mod_cast (by omega : N ≤ i - 2 + 4)
        linarith
      calc η ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ))
          ≤ (86 * r) ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ)) := Real.rpow_le_rpow hη0 hη ha
        _ ≤ (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 he0 hb
        _ = ρ := hρdef.symm
    have hp2 : η ^ ((4 * N - 2 - i + 1) / N) ≤ ρ := by
      have hk : (4 * N - 2 - i + 1) / N ≠ 0 := by
        have h1 : N ≤ 4 * N - 2 - i + 1 := by omega
        exact Nat.pos_iff_ne_zero.mp (Nat.div_pos h1 hNpos)
      exact ((pow_le_of_le_one hη0 (hη.trans hx1) hk).trans hη).trans hxρ
    rw [hcf i]
    calc |layPair G R β (2 * (2 * N)) (slice4 N) ((i : ℕ) : ZMod (2 * (2 * N))) - μf ^ 2|
        ≤ η ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ)) * C ^ 2 +
            12 * C ^ 2 * η ^ ((4 * N - 2 - i + 1) / N) := key
      _ ≤ ρ * C ^ 2 + 12 * C ^ 2 * ρ :=
          add_le_add (mul_le_mul_of_nonneg_right hp1 hC2)
            (mul_le_mul_of_nonneg_left hp2 (by positivity))
      _ = 13 * C ^ 2 * ρ := by ring
  -- the four premises of the comparison of the two sums, for the negated terms
  have h1 : ∀ i, i < N → -ch i - -cf i ≤ 9 * C ^ 2 * ε := by
    intro i hi
    have h := abs_le.mp (hnear i (by omega))
    linarith [h.1]
  have h2 : ∀ i, N + 1 ≤ i → i < 2 * N → -ch i - -cf (i + 2 * N) ≤ 9 * C ^ 2 * ε := by
    intro i hi1 hi2
    have e1 : ch i = ch (2 * N - i) := by
      rw [hch i, hch (2 * N - i)]
      have hc : ((i : ℕ) : ZMod (2 * N)) = -((2 * N - i : ℕ) : ZMod (2 * N)) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show i + (2 * N - i) = 2 * N by omega,
          ZMod.natCast_self]
      rw [hc, layPair_neg G R β]
    have e2 : cf (i + 2 * N) = cf (2 * N - i) := by
      rw [hcf (i + 2 * N), hcf (2 * N - i)]
      have hc : ((i + 2 * N : ℕ) : ZMod (2 * (2 * N))) =
          -((2 * N - i : ℕ) : ZMod (2 * (2 * N))) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
          show i + 2 * N + (2 * N - i) = 2 * (2 * N) by omega, ZMod.natCast_self]
      rw [hc, layPair_neg G R β]
    rw [e1, e2]
    have h := abs_le.mp (hnear (2 * N - i) (by omega))
    linarith [h.1]
  -- the two layers at opposite stops of the half circle: their covariance is nonnegative
  have h3 : -ch N ≤ 13 * C ^ 2 * ρ + 9 * C ^ 2 * ε := by
    obtain ⟨k, hk⟩ := hNe
    have hpos := sq_layMean_le_layPair G R hβ0 (Ms := slice4 N) (k - 1) (k - 1) (2 * N)
      (by omega)
    rw [show 2 * (k - 1) + 2 = N by omega, ← hμh] at hpos
    have h0 : 0 ≤ ch N := by
      rw [hch N]
      linarith
    have hb : (0 : ℝ) ≤ 13 * C ^ 2 * ρ + 9 * C ^ 2 * ε := by positivity
    linarith
  have h4 : ∀ i, N ≤ i → i ≤ 3 * N → - -cf i ≤ 13 * C ^ 2 * ρ := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i (3 * N) with hlt3 | hge3
    · have h := (abs_le.mp (hfar i (by omega) (by omega) (by omega))).2
      linarith
    · have hi : i = 3 * N := by omega
      have e : cf (3 * N) = cf N := by
        rw [hcf (3 * N), hcf N]
        have hc : ((3 * N : ℕ) : ZMod (2 * (2 * N))) = -((N : ℕ) : ZMod (2 * (2 * N))) := by
          rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show 3 * N + N = 2 * (2 * N) by omega,
            ZMod.natCast_self]
        rw [hc, layPair_neg G R β]
      rw [hi, e]
      have h := (abs_le.mp (hfar N (by omega) (by omega) (by omega))).2
      linarith
  have hsum := sum_half_sub_sum_full_le N (by omega) (fun i ↦ -ch i) (fun i ↦ -cf i)
    (A := 9 * C ^ 2 * ε) (B := 13 * C ^ 2 * ρ) (by positivity) (by positivity) h1 h2 h3 h4
  simp only [Finset.sum_neg_distrib] at hsum
  -- the variances of the action on the two circles
  have hVh : β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N)) =
      ((2 * N : ℕ) : ℝ) * ∑ i ∈ Finset.range (2 * N), ch i := by
    rw [sq_mul_actionVariance_eq_sum_layPair G R β (2 * N) (Ms := slice4 N),
      sum_zmod_eq_sum_range, ← hμh]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hch i).symm
  have hVf : β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) =
      ((2 * (2 * N) : ℕ) : ℝ) * ∑ i ∈ Finset.range (2 * (2 * N)), cf i := by
    rw [sq_mul_actionVariance_eq_sum_layPair G R β (2 * (2 * N)) (Ms := slice4 N),
      sum_zmod_eq_sum_range, ← hμf]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hcf i).symm
  have hexp : β ^ 2 * defectCurvature (charPlaq G R) β (2 * N) =
      4 * (N : ℝ) * (∑ i ∈ Finset.range (2 * N), ch i -
        ∑ i ∈ Finset.range (2 * (2 * N)), cf i) := by
    rw [defectCurvature_eq_two_mul_actionVariance_sub G R hβ N]
    have e : β ^ 2 * (2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N)) -
        actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))) =
        2 * (β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N))) -
          β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) := by
      ring
    rw [e, hVh, hVf]
    push_cast
    ring
  have hfin : (2 * (N : ℝ) + 1) * (9 * C ^ 2 * ε) + (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ) ≤
      (44 * (N : ℝ) + 35) * C ^ 2 * ρ := by
    have hερ : ε ≤ ρ := hε.trans hxρ
    have hk : (0 : ℝ) ≤ (2 * (N : ℝ) + 1) * (9 * C ^ 2) := by positivity
    have hm := mul_le_mul_of_nonneg_left hερ hk
    calc (2 * (N : ℝ) + 1) * (9 * C ^ 2 * ε) + (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ)
        = (2 * (N : ℝ) + 1) * (9 * C ^ 2) * ε + (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ) := by ring
      _ ≤ (2 * (N : ℝ) + 1) * (9 * C ^ 2) * ρ + (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ) :=
          add_le_add hm le_rfl
      _ = (44 * (N : ℝ) + 35) * C ^ 2 * ρ := by ring
  have h4N : (0 : ℝ) ≤ 4 * (N : ℝ) := by positivity
  rw [hexp]
  calc -(4 * (N : ℝ) * (44 * (N : ℝ) + 35) * C ^ 2 * ρ)
      = 4 * (N : ℝ) * (-((44 * (N : ℝ) + 35) * C ^ 2 * ρ)) := by ring
    _ ≤ 4 * (N : ℝ) * (-((2 * (N : ℝ) + 1) * (9 * C ^ 2 * ε) +
          (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ))) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hfin) h4N
    _ ≤ 4 * (N : ℝ) * (∑ i ∈ Finset.range (2 * N), ch i -
          ∑ i ∈ Finset.range (2 * (2 * N)), cf i) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsum]) h4N

/-- **The absolute value of `β ^ 2` times the curvature of the comparison.** At `β > 0` and an
    even side `N ≥ 4`, where the box of the side `N` reads at most `r ≤ 1/86`:

    `|β ^ 2 A''(β; 2N)| ≤ 4 N (44 N + 35) C ^ 2 (86 r) ^ ((N - 4) / N)`. -/
theorem abs_sq_mul_defectCurvature_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N)
    (hNe : Even N) {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    |β ^ 2 * defectCurvature (charPlaq G R) β (2 * N)| ≤
      4 * (N : ℝ) * (44 * (N : ℝ) + 35) * layC β d (slice4 N) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) :=
  abs_le.mpr ⟨neg_le_sq_mul_defectCurvature_of_le G R hβ N hN hNe hr hr86,
    sq_mul_defectCurvature_le_of_le G R hβ N hN hr hr86⟩

/-- **THE ABSOLUTE VALUE OF THE CURVATURE OF THE COMPARISON.** At `β > 0` and an even side
    `N ≥ 4`, where the box of the side `N` reads at most `r ≤ 1/86`:

    `|A''(β; 2N)| ≤ 589824 N ^ 7 (44 N + 35) (2d + 1) ^ 2 (86 r) ^ ((N - 4) / N)`. -/
theorem abs_defectCurvature_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N) (hNe : Even N)
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    |defectCurvature (charPlaq G R) β (2 * N)| ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (d : ℝ) + 1) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := by
  have h := abs_sq_mul_defectCurvature_le_of_le G R hβ N hN hNe hr hr86
  rw [layC_slice4, abs_mul, abs_of_nonneg (sq_nonneg β)] at h
  have hβ2 : 0 < β ^ 2 := by positivity
  refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hβ2
  ring

/-- **The slope of the comparison on a stretch of couplings on which the box of half the side
    stays cold.** For `0 < β₁ ≤ β₂` and an even side `N ≥ 4`, where the box of the side `N`
    reads at most `r ≤ 1/86` at every coupling of `[β₁, β₂]`:

    `|A'(β₂; 2N) - A'(β₁; 2N)| ≤
      589824 N ^ 7 (44 N + 35) (2d + 1) ^ 2 (86 r) ^ ((N - 4) / N) (β₂ - β₁)`. -/
theorem abs_defectSlope_sub_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {β₁ β₂ : ℝ}
    (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hN : 4 ≤ N) (hNe : Even N) {r : ℝ}
    (hr : ∀ β ∈ Set.Icc β₁ β₂, swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    |defectSlope (charPlaq G R) β₂ (2 * N) - defectSlope (charPlaq G R) β₁ (2 * N)| ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (d : ℝ) + 1) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) * (β₂ - β₁) := by
  have hs := continuous_charPlaq G R
  have hbound : ∀ β ∈ Set.Icc β₁ β₂, ‖defectCurvature (charPlaq G R) β (2 * N)‖ ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (d : ℝ) + 1) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := fun β hβ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_defectCurvature_le_of_le G R (lt_of_lt_of_le h1 hβ.1) N hN hNe (hr β hβ) hr86
  have h := (convex_Icc β₁ β₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ defectSlope (charPlaq G R) u (2 * N))
    (f' := fun u : ℝ ↦ defectCurvature (charPlaq G R) u (2 * N))
    (fun β _ ↦ (Aperanton.Klitys.hasDerivAt_defectSlope (G := G) hs β (2 * N)).hasDerivWithinAt)
    hbound (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at h
  exact h

end Curvature

/-! ## Part 3. The curvature of the read tilt at tilt zero -/

section ReadTilt

open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D (readCurv)
open Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
  (readCurv_zero)

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The absolute value of the curvature of the read tilt at tilt zero.** At a colder coupling
    `b > 0`, every hotter coupling `β` and a coarse side `2N` with `N ≥ 4` even, where the box
    of the side `N` reads at most `r ≤ 1/86` at `b`:

    `|readCurv G (charPlaq G R) b β (2N) 0| ≤
      589824 N ^ 7 (44 N + 35) (b (2d + 1)) ^ 2 (86 r) ^ ((N - 4) / N)`. -/
theorem abs_readCurv_zero_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 < b)
    (β : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N)
    (hNe : Even N) {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) b N ≤ r) (hr86 : r ≤ 1 / 86) :
    |readCurv G (charPlaq G R) b β (2 * N) 0| ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (b * (2 * (d : ℝ) + 1)) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := by
  rw [readCurv_zero G (continuous_charPlaq G R) b β (2 * N)]
  refine (abs_sq_mul_defectCurvature_le_of_le G R hb N hN hNe hr hr86).trans (le_of_eq ?_)
  rw [layC_slice4]
  ring

end ReadTilt

end

end Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D
