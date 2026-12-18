/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
import Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

/-!
# The step from exponential means on both boxes and the shift of the mean along the tilt

Two bounds between the coarse weights, `P_h ≤ exp (κ_h + E_h) C_h` on the half box and
`exp (κ_f + E_f) C_f ≤ P_f` on the full box, give the step of the comparison with the
exponential mean of the energy kept on BOTH boxes. The difference of the two logarithms is the
integral over the tilt of the shift of the mean of the energy between the two tilted boxes, so
the budget of the step is the two constants and a bound of that shift: no term of the second
order and no supremum of an energy stands in it.

## What is proved

* **The step with two exponential means** (`comparison_step_le_of_weight_bounds_and_two_exp_means`
  for any two measures; `comparison_step_le_of_envelopes_and_two_exp_means` after further common
  kernels): the comparison of the side `2N` at `y'` is at most the comparison of the side `N`
  at `y` plus

  `2 κ_h - κ_f + 2 log ⟨exp E_h⟩ - log ⟨exp E_f⟩`,

  the two means taken with `C_h` and with `C_f`.
* **The mean along a tilt** (`tiltMean`, `tiltMean_zero`, `tiltMean_hasDerivAt`,
  `log_tiltMom_zero_hasDerivAt`, `tiltVar_nonneg`, `tiltMean_mono`): `tiltMean C X t` is the
  mean of `X` under the weight `C exp (t X)`; it is the derivative of the logarithm of the
  tilted total, its own derivative is the variance along the tilt, that variance is
  nonnegative, and the tilted mean does not fall as `t` rises.
* **The tilted totals of two boxes** (`two_log_tiltMom_sub_le_of_meanShift`,
  `two_log_tiltMom_sub_le_of_curvature`): if `2 ⟨X_h⟩_t - ⟨X_f⟩_t ≤ σ` for every `t` of
  `[0, 1]`, then

  `2 (log ∫ exp X_h C_h - log ∫ C_h) - (log ∫ exp X_f C_f - log ∫ C_f) ≤ σ`;

  and the same difference is at most `(2 ⟨X_h⟩_0 - ⟨X_f⟩_0) + w / 2` where
  `2 Var_t X_h - Var_t X_f ≤ w` on `[0, 1]`.
* **The step from the shift of the mean along the tilt**
  (`comparison_step_le_of_envelopes_and_tilt_mean_shift`,
  `comparison_step_le_of_envelopes_slope_and_curvature`,
  `comparison_step_le_of_energy_bounds_and_tilt_mean_shift`): with `Q_h, Q_f ≥ 0`, the
  comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus
  `2 κ_h - κ_f + σ`, and plus `2 κ_h - κ_f + σ₀ + w / 2`; the third statement is the first with
  Wilson's weights on the boxes `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`.
* **The steps from terms on slices with the variance along the tilt**
  (`two_log_ymExpect_exp_centred_le_of_tiltVar`, `twoSliceTermStep_of_tiltVar`,
  `sliceTermStep_of_tiltVar`): under Wilson's measure `2 log ⟨exp (E - ⟨E⟩)⟩ ≤ v` where `v`
  bounds the variance of `E` along the tilt from `0` to `1`; so the step from terms on two
  slices and the step from slice terms hold where

  `2 κ_h - κ_f + v + (∑ C i) σ ≤ δ`.
* **The gap** (`simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_where_cold_at_a_depth`). For every
  compact connected simple Lie group: cold boxes at unbounded couplings, the mass gap
  `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and the divergence
  of those couplings, from the two bounds with `2 κ_h - κ_f + σ ≤ 131/6300` at every coupling
  `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`, at a colder coupling of
  `[0, β_f - Δ]`; and from `2 κ_h - κ_f + σ ≤ 1/45 - deepBar (J N + 1)` on the boxes of the
  sides `2K`, `4K`, `K = 2 ^ J N · N`, asked only where the box of the side `2K` at the colder
  coupling is at most `deepBar (J N + 1)`.

## The sizes

For energies that are sums of the same terms over the two boxes, the full box holding each term
of the half box twice, the means `2 ⟨E_h⟩_t` and `⟨E_f⟩_t` are sums over the same terms: the
shift `2 ⟨E_h⟩_t - ⟨E_f⟩_t` is the sum of the differences of the means of single terms between
the two tilted boxes. The one-sided forms pay the variance of `E_h` on the half box, a sum over
all pairs of its terms; here the variances of the two boxes enter as the difference
`2 Var_t E_h - Var_t E_f`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

noncomputable section

/-! ## Part 1. A real function with a bounded derivative on the unit interval -/

/-- A function whose derivative is at most `σ` on `[0, 1]` rises by at most `σ` from `0` to
    `1`. -/
theorem sub_le_of_deriv_le_on_unit {g g' : ℝ → ℝ} {σ : ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t ≤ σ) :
    g 1 - g 0 ≤ σ := by
  have hk : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ g y - σ * y) (g' t - σ * 1) t :=
    fun t ↦ (hg t).sub ((hasDerivAt_id' t).const_mul σ)
  have hanti : AntitoneOn (fun y : ℝ ↦ g y - σ * y) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hk t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hk t).deriv]
    have := hσ t ⟨ht.1.le, ht.2.le⟩
    linarith
  have h : g 1 - σ * 1 ≤ g 0 - σ * 0 :=
    hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  linarith

/-! ## Part 2. The mean along a tilt on the configurations of a box -/

section Tilt

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The mean of `X` under the weight `C exp (t X)`. -/
def tiltMean (C X : (Link4D N → G) → ℝ) (t : ℝ) : ℝ :=
  tiltMom G C X 1 t / tiltMom G C X 0 t

omit [T2Space G] [SecondCountableTopology G] in
/-- The moment of the order zero at tilt zero is the total of the weight. -/
lemma tiltMom_zero_at_zero (C X : (Link4D N → G) → ℝ) :
    tiltMom G C X 0 0 = ∫ V : Link4D N → G, C V ∂(linkHaar4D G N) := by
  unfold tiltMom
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [zero_mul, Real.exp_zero, pow_zero, one_mul]

omit [T2Space G] [SecondCountableTopology G] in
/-- The moment of the order zero at tilt one is the total of `exp X` times the weight. -/
lemma tiltMom_zero_at_one (C X : (Link4D N → G) → ℝ) :
    tiltMom G C X 0 1 = ∫ V : Link4D N → G, Real.exp (X V) * C V ∂(linkHaar4D G N) := by
  unfold tiltMom
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [one_mul, pow_zero]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean at tilt zero is the mean under the weight.** -/
theorem tiltMean_zero (C X : (Link4D N → G) → ℝ) :
    tiltMean G C X 0 = (∫ V : Link4D N → G, C V * X V ∂(linkHaar4D G N)) /
      ∫ V : Link4D N → G, C V ∂(linkHaar4D G N) := by
  unfold tiltMean
  rw [tiltMom_zero_at_zero]
  congr 1
  unfold tiltMom
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [zero_mul, Real.exp_zero, one_mul, pow_one]
  exact mul_comm _ _

/-- The logarithm of the tilted total has the tilted mean as its derivative. -/
theorem log_tiltMom_zero_hasDerivAt {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (tiltMom G C X 0 τ)) (tiltMean G C X t) t :=
  hasDerivAt_log_tiltMom_zero G hC hX hC0 hZ t

/-- The tilted mean has the variance along the tilt as its derivative. -/
theorem tiltMean_hasDerivAt {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (tiltMean G C X) (tiltVar G C X t) t :=
  hasDerivAt_tiltMean G hC hX hC0 hZ t

/-- **The variance along the tilt is nonnegative.** For a continuous weight `C ≥ 0` of positive
    integral, the variance of `X` under `C exp (t X)` is the mean of `(X - m)²`, `m` the tilted
    mean. -/
theorem tiltVar_nonneg {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X)
    (hC0 : ∀ V, 0 ≤ C V) (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    0 ≤ tiltVar G C X t := by
  have hM0 := tiltMom_zero_pos G hC hX hC0 hZ t
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = tiltMom G C X 1 t / tiltMom G C X 0 t := ⟨_, rfl⟩
  have hmM : m * tiltMom G C X 0 t = tiltMom G C X 1 t := by
    rw [hm]
    exact div_mul_cancel₀ _ hM0.ne'
  have hi : ∀ j : ℕ, Integrable
      (fun V : Link4D N → G ↦ Real.exp (t * X V) * (X V ^ j * C V)) (linkHaar4D G N) :=
    fun j ↦ integrable_continuous_linkHaar4D G (continuous_tiltMom_integrand G hC hX j t)
  have hpt : ∀ V : Link4D N → G, Real.exp (t * X V) * ((X V - m) ^ 2 * C V) =
      Real.exp (t * X V) * (X V ^ 2 * C V) -
        2 * m * (Real.exp (t * X V) * (X V ^ 1 * C V)) +
        m ^ 2 * (Real.exp (t * X V) * (X V ^ 0 * C V)) := by
    intro V
    ring
  have hint : ∫ V : Link4D N → G, Real.exp (t * X V) * ((X V - m) ^ 2 * C V)
        ∂(linkHaar4D G N) =
      tiltMom G C X 2 t - 2 * m * tiltMom G C X 1 t + m ^ 2 * tiltMom G C X 0 t := by
    have hA := hi 2
    have hB := (hi 1).const_mul (2 * m)
    have hD := (hi 0).const_mul (m ^ 2)
    have hAB : Integrable (fun V : Link4D N → G ↦
        Real.exp (t * X V) * (X V ^ 2 * C V) -
          2 * m * (Real.exp (t * X V) * (X V ^ 1 * C V))) (linkHaar4D G N) := hA.sub hB
    calc ∫ V : Link4D N → G, Real.exp (t * X V) * ((X V - m) ^ 2 * C V) ∂(linkHaar4D G N)
        = ∫ V : Link4D N → G, (Real.exp (t * X V) * (X V ^ 2 * C V) -
            2 * m * (Real.exp (t * X V) * (X V ^ 1 * C V)) +
            m ^ 2 * (Real.exp (t * X V) * (X V ^ 0 * C V))) ∂(linkHaar4D G N) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = tiltMom G C X 2 t - 2 * m * tiltMom G C X 1 t + m ^ 2 * tiltMom G C X 0 t := by
          rw [integral_add hAB hD, integral_sub hA hB, integral_const_mul, integral_const_mul]
          rfl
  have hnn : 0 ≤ ∫ V : Link4D N → G, Real.exp (t * X V) * ((X V - m) ^ 2 * C V)
      ∂(linkHaar4D G N) :=
    integral_nonneg fun V ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (hC0 V))
  rw [hint] at hnn
  have hval : tiltVar G C X t * tiltMom G C X 0 t =
      tiltMom G C X 2 t - 2 * m * tiltMom G C X 1 t + m ^ 2 * tiltMom G C X 0 t := by
    unfold tiltVar
    rw [← hm, sub_mul, div_mul_cancel₀ _ hM0.ne', ← hmM]
    ring
  by_contra hneg
  have h1 := mul_neg_of_neg_of_pos (not_le.mp hneg) hM0
  linarith

/-- **The tilted mean does not fall as the tilt rises.** -/
theorem tiltMean_mono {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X)
    (hC0 : ∀ V, 0 ≤ C V) (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) :
    Monotone (tiltMean G C X) :=
  monotone_of_deriv_nonneg
    (fun t ↦ (tiltMean_hasDerivAt G hC hX hC0 hZ t).differentiableAt)
    fun t ↦ by
      rw [(tiltMean_hasDerivAt G hC hX hC0 hZ t).deriv]
      exact tiltVar_nonneg G hC hX hC0 hZ t

/-- **Twice the logarithm of a centred exponential mean under Wilson's measure, through the
    variance along the tilt.** For a continuous plaquette function `s`, a coupling `y` and a
    continuous `E` on the configurations of a box: if the variance of `E - ⟨E⟩` under Wilson's
    weight tilted by `exp (t (E - ⟨E⟩))` is at most `v` for every `t` between `0` and `1`, then
    `2 log ⟨exp (E - ⟨E⟩)⟩ ≤ v`, the means taken with Wilson's measure at `y`. -/
theorem two_log_ymExpect_exp_centred_le_of_tiltVar {s : G → ℝ} (hs : Continuous s) (y : ℝ)
    {E : (Link4D N → G) → ℝ} (hE : Continuous E) {v : ℝ}
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, tiltVar G (wilsonBoltzmann4D s y)
      (fun V ↦ E V - ymExpect4D G s y N E) t ≤ v) :
    2 * Real.log (ymExpect4D G s y N
      (fun V ↦ Real.exp (E V - ymExpect4D G s y N E))) ≤ v := by
  have hW : Continuous (wilsonBoltzmann4D s y : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hZ : 0 < ∫ V : Link4D N → G, wilsonBoltzmann4D s y V ∂(linkHaar4D G N) :=
    wilsonPartition4D_pos G hs y N
  generalize hm : ymExpect4D G s y N E = m at hv ⊢
  have h := log_mean_exp_centred_le_of_tiltVar G hW hE
    (fun V ↦ (wilsonBoltzmann4D_pos s y V).le) hZ hm.symm 1 hv
  have hT : (∫ V : Link4D N → G, Real.exp (1 * (E V - m)) * wilsonBoltzmann4D s y V
        ∂(linkHaar4D G N)) / ∫ V : Link4D N → G, wilsonBoltzmann4D s y V ∂(linkHaar4D G N) =
      ymExpect4D G s y N (fun V ↦ Real.exp (E V - m)) := by
    unfold ymExpect4D wilsonPartition4D
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Real.exp (1 * (E V - m)) * wilsonBoltzmann4D s y V =
      wilsonBoltzmann4D s y V * Real.exp (E V - m)
    rw [one_mul, mul_comm]
  rw [hT] at h
  have e2 : v * 1 ^ 2 / 2 = v / 2 := by ring
  linarith

end Tilt

/-! ## Part 3. The tilted totals of two boxes -/

section TiltTwoBoxes

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The tilted totals of two boxes, from the shift of the mean along the tilt.** For
    continuous weights `C_h, C_f ≥ 0` of positive integral and continuous `X_h, X_f` on the
    configurations of two boxes: if `2 ⟨X_h⟩_t - ⟨X_f⟩_t ≤ σ` for every `t` of `[0, 1]`, the
    means under `C_h exp (t X_h)` and `C_f exp (t X_f)`, then twice the rise of the logarithm of
    the tilted total of the first box from `t = 0` to `t = 1`, less that rise on the second
    box, is at most `σ`. -/
theorem two_log_tiltMom_sub_le_of_meanShift {Nh Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nh μ)]
    [∀ μ, NeZero (Nf μ)] {Ch Xh : (Link4D Nh → G) → ℝ} {Cf Xf : (Link4D Nf → G) → ℝ}
    (hCh : Continuous Ch) (hXh : Continuous Xh) (hCh0 : ∀ V, 0 ≤ Ch V)
    (hZh : 0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh))
    (hCf : Continuous Cf) (hXf : Continuous Xf) (hCf0 : ∀ V, 0 ≤ Cf V)
    (hZf : 0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) {σ : ℝ}
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t ≤ σ) :
    2 * (Real.log (tiltMom G Ch Xh 0 1) - Real.log (tiltMom G Ch Xh 0 0)) -
      (Real.log (tiltMom G Cf Xf 0 1) - Real.log (tiltMom G Cf Xf 0 0)) ≤ σ := by
  have hg : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ 2 * Real.log (tiltMom G Ch Xh 0 τ) - Real.log (tiltMom G Cf Xf 0 τ))
      (2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t) t := fun t ↦
    ((log_tiltMom_zero_hasDerivAt G hCh hXh hCh0 hZh t).const_mul 2).sub
      (log_tiltMom_zero_hasDerivAt G hCf hXf hCf0 hZf t)
  have h : 2 * Real.log (tiltMom G Ch Xh 0 1) - Real.log (tiltMom G Cf Xf 0 1) -
      (2 * Real.log (tiltMom G Ch Xh 0 0) - Real.log (tiltMom G Cf Xf 0 0)) ≤ σ :=
    sub_le_of_deriv_le_on_unit
      (g := fun τ : ℝ ↦ 2 * Real.log (tiltMom G Ch Xh 0 τ) - Real.log (tiltMom G Cf Xf 0 τ))
      (g' := fun τ : ℝ ↦ 2 * tiltMean G Ch Xh τ - tiltMean G Cf Xf τ) hg hσ
  linarith

/-- **The tilted totals of two boxes, from the shift at tilt zero and the curvature.** With
    the weights and the functions of `two_log_tiltMom_sub_le_of_meanShift`: if
    `2 Var_t X_h - Var_t X_f ≤ w` for every `t` of `[0, 1]`, the variances under
    `C_h exp (t X_h)` and `C_f exp (t X_f)`, then twice the rise of the logarithm of the tilted
    total of the first box, less that rise on the second box, is at most
    `(2 ⟨X_h⟩_0 - ⟨X_f⟩_0) + w / 2`. -/
theorem two_log_tiltMom_sub_le_of_curvature {Nh Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nh μ)]
    [∀ μ, NeZero (Nf μ)] {Ch Xh : (Link4D Nh → G) → ℝ} {Cf Xf : (Link4D Nf → G) → ℝ}
    (hCh : Continuous Ch) (hXh : Continuous Xh) (hCh0 : ∀ V, 0 ≤ Ch V)
    (hZh : 0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh))
    (hCf : Continuous Cf) (hXf : Continuous Xf) (hCf0 : ∀ V, 0 ≤ Cf V)
    (hZf : 0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) {w : ℝ}
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * tiltVar G Ch Xh t - tiltVar G Cf Xf t ≤ w) :
    2 * (Real.log (tiltMom G Ch Xh 0 1) - Real.log (tiltMom G Ch Xh 0 0)) -
        (Real.log (tiltMom G Cf Xf 0 1) - Real.log (tiltMom G Cf Xf 0 0)) ≤
      2 * tiltMean G Ch Xh 0 - tiltMean G Cf Xf 0 + w / 2 := by
  have hg : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ 2 * Real.log (tiltMom G Ch Xh 0 τ) - Real.log (tiltMom G Cf Xf 0 τ))
      (2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t) t := fun t ↦
    ((log_tiltMom_zero_hasDerivAt G hCh hXh hCh0 hZh t).const_mul 2).sub
      (log_tiltMom_zero_hasDerivAt G hCf hXf hCf0 hZf t)
  have hg' : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ 2 * tiltMean G Ch Xh τ - tiltMean G Cf Xf τ)
      (2 * tiltVar G Ch Xh t - tiltVar G Cf Xf t) t := fun t ↦
    ((tiltMean_hasDerivAt G hCh hXh hCh0 hZh t).const_mul 2).sub
      (tiltMean_hasDerivAt G hCf hXf hCf0 hZf t)
  have h : 2 * Real.log (tiltMom G Ch Xh 0 1) - Real.log (tiltMom G Cf Xf 0 1) ≤
      2 * Real.log (tiltMom G Ch Xh 0 0) - Real.log (tiltMom G Cf Xf 0 0) +
        (2 * tiltMean G Ch Xh 0 - tiltMean G Cf Xf 0) * 1 + w * 1 ^ 2 / 2 :=
    le_taylor_two_of_deriv2_le
      (g := fun τ : ℝ ↦ 2 * Real.log (tiltMom G Ch Xh 0 τ) - Real.log (tiltMom G Cf Xf 0 τ))
      (g' := fun τ : ℝ ↦ 2 * tiltMean G Ch Xh τ - tiltMean G Cf Xf τ)
      (g'' := fun τ : ℝ ↦ 2 * tiltVar G Ch Xh τ - tiltVar G Cf Xf τ) hg hg' 1
      fun t ht ↦ hw t (by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact ht)
  have e1 : (2 * tiltMean G Ch Xh 0 - tiltMean G Cf Xf 0) * 1 =
      2 * tiltMean G Ch Xh 0 - tiltMean G Cf Xf 0 := mul_one _
  have e2 : w * 1 ^ 2 / 2 = w / 2 := by ring
  linarith

end TiltTwoBoxes

/-! ## Part 4. The step with the exponential means of both boxes, for any two measures -/

section TwoBoxes

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the comparison from two bounds between the weights, with the exponential
    means of both boxes.** Let the totals of the two boxes of the side `N` at `y` be the
    integrals of `W_h, W_f` and those of the side `2N` at `y'` the integrals of `P_h, P_f`. If
    `P_h ≤ exp (κ_h + E_h) W_h` and `exp (κ_f + E_f) W_f ≤ P_f` everywhere, and the integral of
    `exp E_f · W_f` is positive, then the comparison of the side `2N` at `y'` is at most the
    comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 log ⟨exp E_h⟩ - log ⟨exp E_f⟩`, the two means taken with `W_h` and with
    `W_f`. -/
theorem comparison_step_le_of_weight_bounds_and_two_exp_means {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh Ph Eh : Ξh → ℝ} {Wf Pf Ef : Ξf → ℝ}
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Ph V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Pf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * Wh V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * Wf V ≤ Pf V)
    (hWEh : Integrable (fun V ↦ Real.exp (Eh V) * Wh V) μh)
    (hWEf : Integrable (fun V ↦ Real.exp (Ef V) * Wf V) μf)
    (hJf : 0 < ∫ V, Real.exp (Ef V) * Wf V ∂μf) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (Eh V) * Wh V ∂μh) / ∫ V, Wh V ∂μh) -
        Real.log ((∫ V, Real.exp (Ef V) * Wf V ∂μf) / ∫ V, Wf V ∂μf)) := by
  have pmh : 0 < ∫ V, Wh V ∂μh := by
    rw [h1h]
    exact wilsonPartition4D_pos G hs y (boxHalf4D N)
  have pmf : 0 < ∫ V, Wf V ∂μf := by
    rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D N)
  have pIh : 0 < ∫ V, Ph V ∂μh := by
    rw [hIh]
    exact wilsonPartition4D_pos G hs y' (boxHalf4D (2 * N))
  have pIf : 0 < ∫ V, Pf V ∂μf := by
    rw [hIf]
    exact wilsonPartition4D_pos G hs y' (boxFull4D (2 * N))
  -- the half box: the upper bound of its total
  have hpth : ∀ V, Ph V ≤ Real.exp κh * (Real.exp (Eh V) * Wh V) := fun V ↦ by
    have h1 := hup V
    rw [Real.exp_add, mul_assoc] at h1
    exact h1
  have hup' : ∫ V, Ph V ∂μh ≤ Real.exp κh * ∫ V, Real.exp (Eh V) * Wh V ∂μh := by
    calc ∫ V, Ph V ∂μh ≤ ∫ V, Real.exp κh * (Real.exp (Eh V) * Wh V) ∂μh :=
          integral_mono (integrable_of_zero_lt_integral pIh) (hWEh.const_mul _) hpth
      _ = Real.exp κh * ∫ V, Real.exp (Eh V) * Wh V ∂μh := integral_const_mul _ _
  have pJh : 0 < ∫ V, Real.exp (Eh V) * Wh V ∂μh := by
    by_contra hneg
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos κh).le (not_lt.mp hneg)
    linarith
  have hlogh : Real.log (∫ V, Ph V ∂μh) ≤
      κh + Real.log (∫ V, Real.exp (Eh V) * Wh V ∂μh) := by
    calc Real.log (∫ V, Ph V ∂μh)
        ≤ Real.log (Real.exp κh * ∫ V, Real.exp (Eh V) * Wh V ∂μh) :=
          Real.log_le_log pIh hup'
      _ = κh + Real.log (∫ V, Real.exp (Eh V) * Wh V ∂μh) := by
          rw [Real.log_mul (Real.exp_pos κh).ne' pJh.ne', Real.log_exp]
  -- the full box: the lower bound of its total
  have hptf : ∀ V, Real.exp κf * (Real.exp (Ef V) * Wf V) ≤ Pf V := fun V ↦ by
    have h1 := hlo V
    rw [Real.exp_add, mul_assoc] at h1
    exact h1
  have hlo' : Real.exp κf * ∫ V, Real.exp (Ef V) * Wf V ∂μf ≤ ∫ V, Pf V ∂μf := by
    calc Real.exp κf * ∫ V, Real.exp (Ef V) * Wf V ∂μf
        = ∫ V, Real.exp κf * (Real.exp (Ef V) * Wf V) ∂μf := (integral_const_mul _ _).symm
      _ ≤ ∫ V, Pf V ∂μf :=
          integral_mono (hWEf.const_mul _) (integrable_of_zero_lt_integral pIf) hptf
  have hlogf : κf + Real.log (∫ V, Real.exp (Ef V) * Wf V ∂μf) ≤
      Real.log (∫ V, Pf V ∂μf) := by
    calc κf + Real.log (∫ V, Real.exp (Ef V) * Wf V ∂μf)
        = Real.log (Real.exp κf * ∫ V, Real.exp (Ef V) * Wf V ∂μf) := by
          rw [Real.log_mul (Real.exp_pos κf).ne' hJf.ne', Real.log_exp]
      _ ≤ Real.log (∫ V, Pf V ∂μf) :=
          Real.log_le_log (mul_pos (Real.exp_pos _) hJf) hlo'
  have e1 := swapDefect4D_eq_logs (G := G) s hy' (2 * N)
  have e2 := swapDefect4D_eq_logs (G := G) s hy N
  rw [← hIh, ← hIf] at e1
  rw [← h1h, ← h1f] at e2
  rw [Real.log_div pJh.ne' pmh.ne', Real.log_div hJf.ne' pmf.ne']
  linarith

end TwoBoxes

/-! ## Part 5. The step after further common kernels -/

section Steps

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the comparison after further common kernels, with the exponential means of
    both boxes.** With continuous kernels `K_h, K_f` of unit integral from the two boxes of the
    side `2N` to those of the side `N`, continuous kernels `Q_h, Q_f` of unit integral from the
    two boxes of the side `N` to two coarser boxes, `Q_f ≥ 0`,
    `P = pushWeight Q (coarseBoltzmann4D G K s y')` and `C = coarseBoltzmann4D G Q s y` on each
    coarser box, and continuous energies `E_h, E_f`: if `P_h ≤ exp (κ_h + E_h) C_h` and
    `exp (κ_f + E_f) C_f ≤ P_f` at every configuration, then the comparison of the side `2N` at
    `y'` is at most the comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 log ⟨exp E_h⟩ - log ⟨exp E_f⟩`, the two means taken with `C_h` and with
    `C_f`. -/
theorem comparison_step_le_of_envelopes_and_two_exp_means {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (Eh V) * coarseBoltzmann4D G Qh s y V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y (boxHalf4D N)) -
        Real.log ((∫ V, Real.exp (Ef V) * coarseBoltzmann4D G Qf s y V
              ∂(linkHaar4D G Mf)) / wilsonPartition4D G s y (boxFull4D N))) := by
  have hCKh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCKf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hIh : ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [integral_pushWeight hQh hQhn hCKh]
    exact wilsonPartition4D_soft_block_eq G hKh hKhn hs y'
  have hIf : ∫ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)) := by
    rw [integral_pushWeight hQf hQfn hCKf]
    exact wilsonPartition4D_soft_block_eq G hKf hKfn hs y'
  have hZf : 0 < ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D N)
  have hJf : 0 < ∫ V, Real.exp (Ef V) * coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qf s y) Ef]
    exact tiltMom_zero_pos G hCQf hEfc (fun V ↦ coarseBoltzmann4D_nonneg hQf0 s y V) hZf 1
  have h := comparison_step_le_of_weight_bounds_and_two_exp_means hs hy hy' N
    (linkHaar4D G Mh) (linkHaar4D G Mf) h1h h1f hIh hIf hup hlo
    (((Real.continuous_exp.comp hEhc).mul hCQh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((Real.continuous_exp.comp hEfc).mul hCQf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hJf
  rw [h1h, h1f] at h
  exact h

/-- **The step of the comparison from two bounds between the coarse weights and the shift of
    the mean along the tilt.** With the kernels of
    `comparison_step_le_of_envelopes_and_two_exp_means`, `Q_h ≥ 0` and `Q_f ≥ 0`: if
    `P_h ≤ exp (κ_h + E_h) C_h`, `exp (κ_f + E_f) C_f ≤ P_f`, and for every `t` of `[0, 1]`
    twice the mean of `E_h` under `C_h exp (t E_h)` less the mean of `E_f` under
    `C_f exp (t E_f)` is at most `σ`, then the comparison of the side `2N` at `y'` is at most
    the comparison of the side `N` at `y` plus `2 κ_h - κ_f + σ`. -/
theorem comparison_step_le_of_envelopes_and_tilt_mean_shift {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf σ : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V)
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltMean G (coarseBoltzmann4D G Qh s y) Eh t -
        tiltMean G (coarseBoltzmann4D G Qf s y) Ef t ≤ σ) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (2 * κh - κf + σ) := by
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hZh' : 0 < wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_pos G hs y (boxHalf4D N)
  have hZf' : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hZh : 0 < ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) := by
    rw [h1h]
    exact hZh'
  have hZf : 0 < ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [h1f]
    exact hZf'
  have hC0h : ∀ V, 0 ≤ coarseBoltzmann4D G Qh s y V :=
    fun V ↦ coarseBoltzmann4D_nonneg hQh0 s y V
  have hC0f : ∀ V, 0 ≤ coarseBoltzmann4D G Qf s y V :=
    fun V ↦ coarseBoltzmann4D_nonneg hQf0 s y V
  have pJh : 0 < ∫ V, Real.exp (Eh V) * coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qh s y) Eh]
    exact tiltMom_zero_pos G hCQh hEhc hC0h hZh 1
  have pJf : 0 < ∫ V, Real.exp (Ef V) * coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qf s y) Ef]
    exact tiltMom_zero_pos G hCQf hEfc hC0f hZf 1
  have hstep := comparison_step_le_of_envelopes_and_two_exp_means hs hy hy' N hKh hKhn hKf
    hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hup hlo
  have htilt := two_log_tiltMom_sub_le_of_meanShift G hCQh hEhc hC0h hZh hCQf hEfc hC0f hZf hσ
  rw [tiltMom_zero_at_one G (coarseBoltzmann4D G Qh s y) Eh,
    tiltMom_zero_at_zero G (coarseBoltzmann4D G Qh s y) Eh,
    tiltMom_zero_at_one G (coarseBoltzmann4D G Qf s y) Ef,
    tiltMom_zero_at_zero G (coarseBoltzmann4D G Qf s y) Ef, h1h, h1f] at htilt
  rw [Real.log_div pJh.ne' hZh'.ne', Real.log_div pJf.ne' hZf'.ne'] at hstep
  linarith

/-- **The step of the comparison from two bounds between the coarse weights, the shift of the
    mean at tilt zero and the curvature of the tilt.** With the kernels of
    `comparison_step_le_of_envelopes_and_tilt_mean_shift`: if `P_h ≤ exp (κ_h + E_h) C_h`,
    `exp (κ_f + E_f) C_f ≤ P_f`, twice the mean of `E_h` under `C_h` less the mean of `E_f`
    under `C_f` is at most `σ₀`, and for every `t` of `[0, 1]` twice the variance of `E_h`
    under `C_h exp (t E_h)` less the variance of `E_f` under `C_f exp (t E_f)` is at most `w`,
    then the comparison of the side `2N` at `y'` is at most the comparison of the side `N` at
    `y` plus `2 κ_h - κ_f + σ₀ + w / 2`. -/
theorem comparison_step_le_of_envelopes_slope_and_curvature {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf σ₀ w : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V)
    (hσ₀ : 2 * tiltMean G (coarseBoltzmann4D G Qh s y) Eh 0 -
      tiltMean G (coarseBoltzmann4D G Qf s y) Ef 0 ≤ σ₀)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltVar G (coarseBoltzmann4D G Qh s y) Eh t -
        tiltVar G (coarseBoltzmann4D G Qf s y) Ef t ≤ w) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (2 * κh - κf + σ₀ + w / 2) := by
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hZh' : 0 < wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_pos G hs y (boxHalf4D N)
  have hZf' : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hZh : 0 < ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) := by
    rw [h1h]
    exact hZh'
  have hZf : 0 < ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [h1f]
    exact hZf'
  have hC0h : ∀ V, 0 ≤ coarseBoltzmann4D G Qh s y V :=
    fun V ↦ coarseBoltzmann4D_nonneg hQh0 s y V
  have hC0f : ∀ V, 0 ≤ coarseBoltzmann4D G Qf s y V :=
    fun V ↦ coarseBoltzmann4D_nonneg hQf0 s y V
  have pJh : 0 < ∫ V, Real.exp (Eh V) * coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qh s y) Eh]
    exact tiltMom_zero_pos G hCQh hEhc hC0h hZh 1
  have pJf : 0 < ∫ V, Real.exp (Ef V) * coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qf s y) Ef]
    exact tiltMom_zero_pos G hCQf hEfc hC0f hZf 1
  have hstep := comparison_step_le_of_envelopes_and_two_exp_means hs hy hy' N hKh hKhn hKf
    hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hup hlo
  have htilt := two_log_tiltMom_sub_le_of_curvature G hCQh hEhc hC0h hZh hCQf hEfc hC0f hZf hw
  rw [tiltMom_zero_at_one G (coarseBoltzmann4D G Qh s y) Eh,
    tiltMom_zero_at_zero G (coarseBoltzmann4D G Qh s y) Eh,
    tiltMom_zero_at_one G (coarseBoltzmann4D G Qf s y) Ef,
    tiltMom_zero_at_zero G (coarseBoltzmann4D G Qf s y) Ef, h1h, h1f] at htilt
  rw [Real.log_div pJh.ne' hZh'.ne', Real.log_div pJf.ne' hZf'.ne'] at hstep
  linarith

end Steps

/-! ## Part 6. Wilson's weights at the side `2N`, and the steps from terms on slices -/

section Wilson

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step from two bounds against Wilson's weight and the shift of the mean along the
    tilt.** At the even side `2N`, on the boxes `cons4 (2N) (slice4 N)` and
    `cons4 (4N) (slice4 N)`: let `P_h`, `P_f` have the totals of the two boxes of the side `4N`
    at `y'`, and let `E_h`, `E_f` be continuous. If `P_h ≤ exp (κ_h + E_h) W` and
    `exp (κ_f + E_f) W ≤ P_f` at every configuration, `W` Wilson's weight at `y`, and for every
    `t` of `[0, 1]` twice the mean of `E_h` under `W exp (t E_h)` less the mean of `E_f` under
    `W exp (t E_f)` is at most `σ`, then `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + σ`. -/
theorem comparison_step_le_of_energy_bounds_and_tilt_mean_shift {d : ℕ}
    (R : ContUnitaryRep G d) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf σ : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltMean G (wilsonBoltzmann4D (charPlaq G R) y) Eh t -
        tiltMean G (wilsonBoltzmann4D (charPlaq G R) y) Ef t ≤ σ) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) + (2 * κh - κf + σ) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hWh : Continuous (wilsonBoltzmann4D (charPlaq G R) y :
      (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) := continuous_wilsonBoltzmann4D G hs y
  have hWf : Continuous (wilsonBoltzmann4D (charPlaq G R) y :
      (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have h1h : ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y (boxHalf4D (2 * N)) :=
    wilsonPartition4D_congr_sides G (s := charPlaq G R) (β := y)
      (boxHalf4D_two_mul_eq_cons4 N).symm
  have h1f : ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y (boxFull4D (2 * N)) :=
    wilsonPartition4D_congr_sides G (s := charPlaq G R) (β := y)
      (boxFull4D_two_mul_eq_cons4 N).symm
  have hZh : 0 < ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) := by
    rw [h1h]
    exact wilsonPartition4D_pos G hs y (boxHalf4D (2 * N))
  have hZf : 0 < ∫ V, wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) := by
    rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D (2 * N))
  have hW0h : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      0 ≤ wilsonBoltzmann4D (charPlaq G R) y V :=
    fun V ↦ (wilsonBoltzmann4D_pos (charPlaq G R) y V).le
  have hW0f : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      0 ≤ wilsonBoltzmann4D (charPlaq G R) y V :=
    fun V ↦ (wilsonBoltzmann4D_pos (charPlaq G R) y V).le
  have pJh : 0 < ∫ V, Real.exp (Eh V) * wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) := by
    rw [← tiltMom_zero_at_one G (wilsonBoltzmann4D (charPlaq G R) y) Eh]
    exact tiltMom_zero_pos G hWh hEh hW0h hZh 1
  have pJf : 0 < ∫ V, Real.exp (Ef V) * wilsonBoltzmann4D (charPlaq G R) y V
      ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) := by
    rw [← tiltMom_zero_at_one G (wilsonBoltzmann4D (charPlaq G R) y) Ef]
    exact tiltMom_zero_pos G hWf hEf hW0f hZf 1
  have hstep := comparison_step_le_of_weight_bounds_and_two_exp_means hs hy hy' (2 * N)
    (linkHaar4D G (cons4 (2 * N) (slice4 N)))
    (linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N)))
    (Wh := wilsonBoltzmann4D (charPlaq G R) y) (Ph := Ph) (Eh := Eh)
    (Wf := wilsonBoltzmann4D (charPlaq G R) y) (Pf := Pf) (Ef := Ef)
    h1h h1f hIh hIf hup hlo
    (((Real.continuous_exp.comp hEh).mul hWh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((Real.continuous_exp.comp hEf).mul hWf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) pJf
  have htilt := two_log_tiltMom_sub_le_of_meanShift G hWh hEh hW0h hZh hWf hEf hW0f hZf hσ
  rw [tiltMom_zero_at_one G (wilsonBoltzmann4D (charPlaq G R) y) Eh,
    tiltMom_zero_at_zero G (wilsonBoltzmann4D (charPlaq G R) y) Eh,
    tiltMom_zero_at_one G (wilsonBoltzmann4D (charPlaq G R) y) Ef,
    tiltMom_zero_at_zero G (wilsonBoltzmann4D (charPlaq G R) y) Ef] at htilt
  rw [Real.log_div pJh.ne' hZh.ne', Real.log_div pJf.ne' hZf.ne'] at hstep
  linarith

/-- **The step from terms on two slices holds with the variance along the tilt in the place of
    the exponential mean.** With the functions, the terms and the two bounds of
    `TwoSliceTermStep`, `E_h = ∑ Φ i (q i)` and a bound `v` of the variance of `E_h - ⟨E_h⟩`
    under Wilson's weight at `y` tilted by `exp (t (E_h - ⟨E_h⟩))`, `t` between `0` and `1`:
    if `2 κ_h - κ_f + v + (∑ C i) σ ≤ δ`, the step holds with the factor `σ` and the budget
    `δ`. -/
theorem twoSliceTermStep_of_tiltVar {d : ℕ} (R : ContUnitaryRep G d) {y y' σ δ : ℝ} (K : ℕ)
    [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))]
    {Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K))))
    {ι : Type} (S : Finset ι)
    (Φ : ι → (Link3D (slice4 K) → G) → (Link3D (slice4 K) → G) → ℝ)
    (hΦ : ∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 K) → G) × (Link3D (slice4 K) → G) ↦ Φ i x.1 x.2))
    (hΦl : ∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (Va Vb : Link3D (slice4 K) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb)
    (hΦr : ∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (Va Vb : Link3D (slice4 K) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ Va Vb : Link3D (slice4 K) → G, |Φ i Va Vb| ≤ C i)
    (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ K)
    (p p' : ι → ZMod (2 * (2 * K))) (q : ι → ZMod (2 * K)) {κh κf v : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S,
        (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
        (fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦
          (∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
              (fun W ↦ ∑ i ∈ S, pairAt (Φ i) (n i) (q i) W)) t ≤ v)
    (hbud : 2 * κh - κf + v + (∑ i ∈ S, C i) * σ ≤ δ) :
    TwoSliceTermStep R y y' σ δ K := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hcq : ∀ i ∈ S, Continuous (pairAt (L := 2 * K) (Φ i) (n i) (q i)) := fun i hi ↦
    continuous_pairAt (hΦ i hi) (n i) (q i)
  have hEh : Continuous fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦
      ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V := continuous_finsetSum S hcq
  have hlog : 2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
      (fun V ↦ Real.exp ((∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) -
        ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
          (fun W ↦ ∑ i ∈ S, pairAt (Φ i) (n i) (q i) W)))) ≤ v :=
    two_log_ymExpect_exp_centred_le_of_tiltVar G hs y hEh hv
  exact ⟨Ph, Pf, ι, S, Φ, C, n, p, p', q, κh, κf, hIh, hIf, hΦ, hΦl, hΦr, hC, hn, hup, hlo,
    by linarith⟩

/-- **The step from slice terms holds with the variance along the tilt in the place of the
    exponential mean.** With the functions, the terms and the two bounds of `SliceTermStep`,
    `E_h = ∑ o i (slice q i)` and a bound `v` of the variance of `E_h - ⟨E_h⟩` under Wilson's
    weight at `y` tilted by `exp (t (E_h - ⟨E_h⟩))`, `t` between `0` and `1`: if
    `2 κ_h - κ_f + v + (∑ c i) σ ≤ δ`, the step holds with the factor `σ` and the budget
    `δ`. -/
theorem sliceTermStep_of_tiltVar {d : ℕ} (R : ContUnitaryRep G d) {y y' σ δ : ℝ} (K : ℕ)
    [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))]
    {Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K))))
    {ι : Type} (S : Finset ι) (o : ι → (Link3D (slice4 K) → G) → ℝ)
    (ho : ∀ i ∈ S, Continuous (o i))
    (hog : ∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (V : Link3D (slice4 K) → G),
      o i (gauge3D g V) = o i V)
    (ho0 : ∀ i ∈ S, ∀ V, 0 ≤ o i V) (c : ι → ℝ) (hoc : ∀ i ∈ S, ∀ V, o i V ≤ c i)
    (p p' : ι → ZMod (2 * (2 * K))) (q : ι → ZMod (2 * K)) {κh κf v : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, o i (sliceAt (q i) V)) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S, (o i (sliceAt (p i) V) + o i (sliceAt (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
        (fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦
          (∑ i ∈ S, o i (sliceAt (q i) V)) -
            ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
              (fun W ↦ ∑ i ∈ S, o i (sliceAt (q i) W))) t ≤ v)
    (hbud : 2 * κh - κf + v + (∑ i ∈ S, c i) * σ ≤ δ) :
    SliceTermStep R y y' σ δ K := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hcq : ∀ i ∈ S, Continuous
      (fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦ o i (sliceAt (q i) V)) := fun i hi ↦
    (ho i hi).comp (continuous_sliceAt (q i))
  have hEh : Continuous fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦
      ∑ i ∈ S, o i (sliceAt (q i) V) := continuous_finsetSum S hcq
  have hlog : 2 * Real.log (ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
      (fun V ↦ Real.exp ((∑ i ∈ S, o i (sliceAt (q i) V)) -
        ymExpect4D G (charPlaq G R) y (cons4 (2 * K) (slice4 K))
          (fun W ↦ ∑ i ∈ S, o i (sliceAt (q i) W))))) ≤ v :=
    two_log_ymExpect_exp_centred_le_of_tiltVar G hs y hEh hv
  exact ⟨Ph, Pf, ι, S, o, c, p, p', q, κh, κf, hIh, hIf, ho, hog, ho0, hoc, hup, hlo,
    by linarith⟩

end Wilson

/-! ## Part 7. The gap -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from two bounds between the coarse weights and the shift of the mean along the
    tilt.** Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side,
    `a_UV > 0` a spacing and `Δ > 0` a shift. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, block kernels `K_h, K_f` of unit integral from the two boxes of the
    side `2N` to those of the side `N`, further kernels `Q_h, Q_f ≥ 0` of unit integral to two
    coarser boxes, continuous energies `E_h`, `E_f` of the coarser boxes and numbers `κ_h`,
    `κ_f`, `σ` with

    `P_h ≤ exp (κ_h + E_h) C_h`,   `exp (κ_f + E_f) C_f ≤ P_f`,

    `2 ⟨E_h⟩_t - ⟨E_f⟩_t ≤ σ` for every `t` of `[0, 1]`,   `2 κ_h - κ_f + σ ≤ 131 / 6300`,

    the means under `C_h exp (t E_h)` and `C_f exp (t E_f)`. Then cold boxes exist at unbounded
    couplings, the datum of the time-slice fields along the last cold couplings of the base has
    the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
          (κh κf σ : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          (∀ U V, 0 ≤ Qh U V) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            2 * tiltMean G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c) Eh t -
              tiltMean G (coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c) Ef t ≤ σ) ∧
          2 * κh - κf + σ ≤ 131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, σ,
      hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hup, hlo, hσ,
      hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_envelopes_and_tilt_mean_shift hs h1 hy' N
      hKh hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hup hlo hσ
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions with the budget asked where the colder box is deep cold.** With
    the group, the base side, the spacing and the shift as before and `J` any function of the
    side, `K = 2 ^ J N · N`: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and
    every side `N ≥ 32 · 13728` there is a coupling `β_c` of `[0, β_f - Δ]` such that, if the
    box of the side `2K` at `β_c` is at most `deepBar (J N + 1)`, there are block kernels from
    the boxes of the side `4K` to the boxes of the side `2K`, further kernels, energies and
    numbers as in `simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_at_a_depth`, with
    the two bounds, the bound `σ` of the shift of the mean along the tilt, and

    `2 κ_h - κ_f + σ ≤ 1 / 45 - deepBar (J N + 1)`.

    Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
            (Kh : (Link4D (boxHalf4D (2 * (2 * (2 ^ J N * N)))) → G) →
              (Link4D (boxHalf4D (2 * (2 ^ J N * N))) → G) → ℝ)
            (Kf : (Link4D (boxFull4D (2 * (2 * (2 ^ J N * N)))) → G) →
              (Link4D (boxFull4D (2 * (2 ^ J N * N))) → G) → ℝ)
            (Qh : (Link4D (boxHalf4D (2 * (2 ^ J N * N))) → G) → (Link4D Mh → G) → ℝ)
            (Qf : (Link4D (boxFull4D (2 * (2 ^ J N * N))) → G) → (Link4D Mf → G) → ℝ)
            (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
            (κh κf σ : ℝ),
            Continuous (Function.uncurry Kh) ∧
            (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D (2 * (2 ^ J N * N)))) = 1) ∧
            Continuous (Function.uncurry Kf) ∧
            (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D (2 * (2 ^ J N * N)))) = 1) ∧
            Continuous (Function.uncurry Qh) ∧
            (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
            (∀ U V, 0 ≤ Qh U V) ∧
            Continuous (Function.uncurry Qf) ∧
            (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
            (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
            (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
              Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
            (∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
              pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              2 * tiltMean G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c) Eh t -
                tiltMean G (coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c) Ef t ≤ σ) ∧
            2 * κh - κf + σ ≤ 1 / 45 - deepBar (J N + 1))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_deep_step_below L M ha hΔ J ?_
  intro β_f N hN hβ
  have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  obtain ⟨β_c, h1, h2, hT⟩ := hstep β_f N hN hβ
  refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
  obtain ⟨Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, σ,
    hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hup, hlo, hσ,
    hloss⟩ := hT hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by linarith
  have h := comparison_step_le_of_envelopes_and_tilt_mean_shift hs h1 hy'
    (2 * (2 ^ J N * N)) hKh hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hup hlo hσ
  linarith

end Simple

end

end Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
