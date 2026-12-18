/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
import Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
import Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D

/-!
# The relative rate of the shift of the mean along the tilt of two energies

For two weights `C_h, C_f ≥ 0` on two boxes and two energies `E_h, E_f`, the comparison of the
two tilted weights `C_h exp (t E_h)`, `C_f exp (t E_f)` is

`D(t) = 2 log ∫ exp (t E_h) C_h - log ∫ exp (t E_f) C_f`,

and its derivative is the shift of the mean of the energy between the two tilted boxes,
`2 ⟨E_h⟩_t - ⟨E_f⟩_t`. With two bounds between the coarse weights,
`P_h ≤ exp (κ_h + E_h) C_h` and `exp (κ_f + E_f) C_f ≤ P_f`, `D(0)` is the comparison of the
colder boxes and `D(1) + 2 κ_h - κ_f` is at least the comparison of the hotter boxes. So a bound
of the shift that is RELATIVE to the tilted comparison itself closes the step.

## What is proved

* **The comparison of two tilted weights** (`envDefect`, `hasDerivAt_envDefect`,
  `envDefect_zero`, `envDefect_one`).
* **The two laws along the tilt** (`one_sub_exp_neg_envDefect_le_mul_exp`,
  `one_sub_exp_neg_envDefect_le_rpow`, `one_sub_exp_neg_envDefect_le_rpow_of_rate`). If the
  shift is at most `Λ (exp D - 1)` on `[0, 1]`, then
  `1 - exp (-D 1) ≤ (1 - exp (-D 0)) exp Λ`. If, at the tilts of `[0, 1)` where `D > 0` and
  `1 - exp (-D) ≤ ū`, the shift is at most `κ` times
  `relRate D = (exp D - 1) log (1 / (1 - exp (-D)))`, then
  `1 - exp (-D 1) ≤ w ^ exp (-κ')` for `1 - exp (-D 0) ≤ w < 1`, `κ < κ'`,
  `w ^ exp (-κ') ≤ ū`; and the same with a rate that is a function of the tilt.
* **The step after further common kernels** (`envDefect_zero_eq_swapDefect4D`,
  `comparison_step_sub_le_envDefect_one`, `comparison_step_mul_law_of_tilt_mean_shift`,
  `comparison_step_rpow_law_of_relative_shift`, `swapDefect4D_le_of_relative_shift`): with the
  two constants taken off the comparison of the hotter boxes, `1 - exp (-A')` is at most
  `(1 - exp (-A)) exp Λ`, or at most `w ^ exp (-κ')`; and the comparison of the side `2N` at
  `y'` is at most `1/45` where `A(y; N) ≤ w`, `w ^ exp (-κ') ≤ 1/46`, `2 κ_h - κ_f ≤ 0` and the
  shift obeys the relative bound on the tilts under `1/46`.
* **The same with Wilson's weights at the side `2N`**
  (`swapDefect4D_le_of_energy_bounds_and_relative_shift`).
* **The gap**
  (`simple_gap_along_lastCold_and_tendsto_of_relative_shift_where_cold_at_a_depth`). For every
  compact connected simple Lie group: cold boxes at unbounded couplings, the mass gap
  `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and the divergence
  of those couplings, where for the block step from the side `4K` to the side `2K`,
  `K = 2 ^ J N · N`, the two bounds hold with `2 κ_h - κ_f ≤ 0` and the shift of the mean along
  the tilt is at most `κ` times the relative size of the tilted comparison, `exp κ < 2 ^ J N + 1`,
  asked only where the box of the side `2K` at the colder coupling is at most
  `deepBar (J N + 1)`.

## The sizes

On the tilts where `D` is small, `relRate D` is `u log (1/u) / (1 - u)` with `u = 1 - exp (-D)`.
At the depth `J` the colder box has `u ≤ deepBar (J + 1)`, and every rate `κ` with
`exp κ < 2 ^ J + 1` is paid: the rate `log 2` from the depth two on.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D
  (one_sub_exp_neg_le_mul_exp_of_deriv_le)
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
  (relRate one_sub_exp_neg_le_rpow_of_deriv_le_relRate
    one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate le_of_one_sub_exp_neg_le_one_div_46
    deepBar_succ_rpow_le)

noncomputable section

/-! ## Part 1. The comparison of two tilted weights -/

section Tilt

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nh Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nh μ)] [∀ μ, NeZero (Nf μ)]

/-- The comparison of the two tilted weights `C_h exp (t X_h)` and `C_f exp (t X_f)`: twice the
    logarithm of the tilted total of the first box less the logarithm of the tilted total of
    the second box. -/
def envDefect (Ch Xh : (Link4D Nh → G) → ℝ) (Cf Xf : (Link4D Nf → G) → ℝ) (t : ℝ) : ℝ :=
  2 * Real.log (tiltMom G Ch Xh 0 t) - Real.log (tiltMom G Cf Xf 0 t)

omit [T2Space G] [SecondCountableTopology G] in
/-- At tilt zero the comparison of the two tilted weights is that of the two weights. -/
lemma envDefect_zero (Ch Xh : (Link4D Nh → G) → ℝ) (Cf Xf : (Link4D Nf → G) → ℝ) :
    envDefect G Ch Xh Cf Xf 0 =
      2 * Real.log (∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh)) -
        Real.log (∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) := by
  unfold envDefect
  rw [tiltMom_zero_at_zero G Ch Xh, tiltMom_zero_at_zero G Cf Xf]

omit [T2Space G] [SecondCountableTopology G] in
/-- At tilt one the comparison of the two tilted weights is that of `exp X_h · C_h` and
    `exp X_f · C_f`. -/
lemma envDefect_one (Ch Xh : (Link4D Nh → G) → ℝ) (Cf Xf : (Link4D Nf → G) → ℝ) :
    envDefect G Ch Xh Cf Xf 1 =
      2 * Real.log (∫ V : Link4D Nh → G, Real.exp (Xh V) * Ch V ∂(linkHaar4D G Nh)) -
        Real.log (∫ V : Link4D Nf → G, Real.exp (Xf V) * Cf V ∂(linkHaar4D G Nf)) := by
  unfold envDefect
  rw [tiltMom_zero_at_one G Ch Xh, tiltMom_zero_at_one G Cf Xf]

/-- **The derivative of the comparison of two tilted weights is the shift of the mean.** For
    continuous weights `C_h, C_f ≥ 0` of positive integral and continuous `X_h, X_f`: the
    comparison of the tilted weights has the derivative `2 ⟨X_h⟩_t - ⟨X_f⟩_t`. -/
theorem hasDerivAt_envDefect {Ch Xh : (Link4D Nh → G) → ℝ} {Cf Xf : (Link4D Nf → G) → ℝ}
    (hCh : Continuous Ch) (hXh : Continuous Xh) (hCh0 : ∀ V, 0 ≤ Ch V)
    (hZh : 0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh))
    (hCf : Continuous Cf) (hXf : Continuous Xf) (hCf0 : ∀ V, 0 ≤ Cf V)
    (hZf : 0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) (t : ℝ) :
    HasDerivAt (envDefect G Ch Xh Cf Xf)
      (2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t) t :=
  ((log_tiltMom_zero_hasDerivAt G hCh hXh hCh0 hZh t).const_mul 2).sub
    (log_tiltMom_zero_hasDerivAt G hCf hXf hCf0 hZf t)

/-- **The first-order law along the tilt.** If the shift of the mean is at most
    `Λ (exp D - 1)` at every tilt of `[0, 1]`, `D` the comparison of the tilted weights, then
    `1 - exp (-D 1) ≤ (1 - exp (-D 0)) exp Λ`. -/
theorem one_sub_exp_neg_envDefect_le_mul_exp {Ch Xh : (Link4D Nh → G) → ℝ}
    {Cf Xf : (Link4D Nf → G) → ℝ}
    (hCh : Continuous Ch) (hXh : Continuous Xh) (hCh0 : ∀ V, 0 ≤ Ch V)
    (hZh : 0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh))
    (hCf : Continuous Cf) (hXf : Continuous Xf) (hCf0 : ∀ V, 0 ≤ Cf V)
    (hZf : 0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) {Λ : ℝ}
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t ≤
      Λ * (Real.exp (envDefect G Ch Xh Cf Xf t) - 1)) :
    1 - Real.exp (-envDefect G Ch Xh Cf Xf 1) ≤
      (1 - Real.exp (-envDefect G Ch Xh Cf Xf 0)) * Real.exp Λ := by
  have h := one_sub_exp_neg_le_mul_exp_of_deriv_le (f := envDefect G Ch Xh Cf Xf)
    (f' := fun t : ℝ ↦ 2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t) (K := Λ) (T := 1)
    zero_le_one (fun t ↦ hasDerivAt_envDefect G hCh hXh hCh0 hZh hCf hXf hCf0 hZf t) hbd
  rwa [mul_one] at h

/-- **The relative law along the tilt, with one rate.** Let `1 - exp (-D 0) ≤ w`, `0 < w < 1`,
    `κ < κ'`, `0 ≤ κ'` and `w ^ exp (-κ') ≤ ū`. If at every tilt of `[0, 1)` where `D > 0` and
    `1 - exp (-D) ≤ ū` the shift of the mean is at most `κ relRate D`, then
    `1 - exp (-D 1) ≤ w ^ exp (-κ')`. -/
theorem one_sub_exp_neg_envDefect_le_rpow {Ch Xh : (Link4D Nh → G) → ℝ}
    {Cf Xf : (Link4D Nf → G) → ℝ}
    (hCh : Continuous Ch) (hXh : Continuous Xh) (hCh0 : ∀ V, 0 ≤ Ch V)
    (hZh : 0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh))
    (hCf : Continuous Cf) (hXf : Continuous Xf) (hCf0 : ∀ V, 0 ≤ Cf V)
    (hZf : 0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) {w κ κ' ū : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-envDefect G Ch Xh Cf Xf 0) ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hū : w ^ Real.exp (-κ') ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < envDefect G Ch Xh Cf Xf t →
      1 - Real.exp (-envDefect G Ch Xh Cf Xf t) ≤ ū →
      2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t ≤
        κ * relRate (envDefect G Ch Xh Cf Xf t)) :
    1 - Real.exp (-envDefect G Ch Xh Cf Xf 1) ≤ w ^ Real.exp (-κ') :=
  one_sub_exp_neg_le_rpow_of_deriv_le_relRate (f := envDefect G Ch Xh Cf Xf)
    (f' := fun t : ℝ ↦ 2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t)
    (fun t ↦ hasDerivAt_envDefect G hCh hXh hCh0 hZh hCf hXf hCf0 hZf t) hw0 hw1 h0 hκ hκ'
    hū h

/-- **The relative law along the tilt, with a rate that is a function of the tilt.** Let
    `1 - exp (-D 0) ≤ w`, `0 < w < 1`, and let `K` have the derivative `k` with `K 0 = 0` and
    `w ^ exp (-K t) ≤ ū` on `[0, 1)`. If at every tilt of `[0, 1)` where `D > 0` and
    `1 - exp (-D) ≤ ū` the shift of the mean is below `k t · relRate D`, then
    `1 - exp (-D 1) ≤ w ^ exp (-K 1)`. -/
theorem one_sub_exp_neg_envDefect_le_rpow_of_rate {Ch Xh : (Link4D Nh → G) → ℝ}
    {Cf Xf : (Link4D Nf → G) → ℝ}
    (hCh : Continuous Ch) (hXh : Continuous Xh) (hCh0 : ∀ V, 0 ≤ Ch V)
    (hZh : 0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh))
    (hCf : Continuous Cf) (hXf : Continuous Xf) (hCf0 : ∀ V, 0 ≤ Cf V)
    (hZf : 0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf)) {K k : ℝ → ℝ} {w ū : ℝ}
    (hK : ∀ t : ℝ, HasDerivAt K (k t) t) (hK0 : K 0 = 0)
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-envDefect G Ch Xh Cf Xf 0) ≤ w)
    (hū : ∀ t ∈ Set.Ico (0 : ℝ) 1, w ^ Real.exp (-K t) ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < envDefect G Ch Xh Cf Xf t →
      1 - Real.exp (-envDefect G Ch Xh Cf Xf t) ≤ ū →
      2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t <
        k t * relRate (envDefect G Ch Xh Cf Xf t)) :
    1 - Real.exp (-envDefect G Ch Xh Cf Xf 1) ≤ w ^ Real.exp (-K 1) :=
  one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate (f := envDefect G Ch Xh Cf Xf)
    (f' := fun t : ℝ ↦ 2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t)
    (fun t ↦ hasDerivAt_envDefect G hCh hXh hCh0 hZh hCf hXf hCf0 hZf t) hK hK0 hw0 hw1 h0
    hū h

end Tilt

/-! ## Part 2. The step after further common kernels -/

section Steps

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The coarse weights of the two boxes of the side `N` after further kernels `Q_h, Q_f ≥ 0`:
    they are continuous, nonnegative, and their integrals are the two totals, which are
    positive. -/
private lemma coarse_pair_facts {s : G → ℝ} (hs : Continuous s) (y : ℝ) (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V) :
    Continuous (coarseBoltzmann4D G Qh s y) ∧ Continuous (coarseBoltzmann4D G Qf s y) ∧
      (∀ V, 0 ≤ coarseBoltzmann4D G Qh s y V) ∧ (∀ V, 0 ≤ coarseBoltzmann4D G Qf s y V) ∧
      (∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
        wilsonPartition4D G s y (boxHalf4D N)) ∧
      (∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
        wilsonPartition4D G s y (boxFull4D N)) ∧
      (0 < ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh)) ∧
      (0 < ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf)) := by
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  refine ⟨CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y,
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y,
    fun V ↦ coarseBoltzmann4D_nonneg hQh0 s y V,
    fun V ↦ coarseBoltzmann4D_nonneg hQf0 s y V, h1h, h1f, ?_, ?_⟩
  · rw [h1h]
    exact wilsonPartition4D_pos G hs y (boxHalf4D N)
  · rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D N)

/-- **At tilt zero the comparison of the two tilted coarse weights is the comparison of the
    side `N`.** For further kernels `Q_h, Q_f` of unit integral and `y ≥ 0`, the comparison at
    tilt zero of the coarse weights `C = coarseBoltzmann4D G Q s y` with any energies is
    `swapDefect4D G s y N`. -/
theorem envDefect_zero_eq_swapDefect4D {s : G → ℝ} (hs : Continuous s) {y : ℝ} (hy : 0 ≤ y)
    (N : ℕ) [NeZero N] {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1)
    (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ) :
    envDefect G (coarseBoltzmann4D G Qh s y) Eh (coarseBoltzmann4D G Qf s y) Ef 0 =
      swapDefect4D G s y N := by
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  rw [envDefect_zero, h1h, h1f]
  exact (swapDefect4D_eq_logs (G := G) s hy N).symm

/-- **The comparison of the hotter boxes, with the two constants taken off, is at most the
    comparison of the two tilted coarse weights at tilt one.** With the kernels of
    `comparison_step_le_of_envelopes_and_tilt_mean_shift`: if `P_h ≤ exp (κ_h + E_h) C_h` and
    `exp (κ_f + E_f) C_f ≤ P_f`, then
    `A(y'; 2N) - (2 κ_h - κ_f) ≤ 2 log ∫ exp E_h C_h - log ∫ exp E_f C_f`. -/
theorem comparison_step_sub_le_envDefect_one {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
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
    (hEfc : Continuous Ef) {κh κf : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) - (2 * κh - κf) ≤
      envDefect G (coarseBoltzmann4D G Qh s y) Eh (coarseBoltzmann4D G Qf s y) Ef 1 := by
  obtain ⟨hCQh, hCQf, hC0h, hC0f, -, -, hZh, hZf⟩ :=
    coarse_pair_facts hs y N hQh hQhn hQh0 hQf hQfn hQf0
  have hZh' : 0 < wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_pos G hs y (boxHalf4D N)
  have hZf' : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have pJh : 0 < ∫ V, Real.exp (Eh V) * coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qh s y) Eh]
    exact tiltMom_zero_pos G hCQh hEhc hC0h hZh 1
  have pJf : 0 < ∫ V, Real.exp (Ef V) * coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) := by
    rw [← tiltMom_zero_at_one G (coarseBoltzmann4D G Qf s y) Ef]
    exact tiltMom_zero_pos G hCQf hEfc hC0f hZf 1
  have hstep := comparison_step_le_of_envelopes_and_two_exp_means hs hy hy' N hKh hKhn hKf
    hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hup hlo
  rw [Real.log_div pJh.ne' hZh'.ne', Real.log_div pJf.ne' hZf'.ne'] at hstep
  have e2 := swapDefect4D_eq_logs (G := G) s hy N
  rw [envDefect_one]
  linarith

/-- **The first-order law of the step.** With the kernels and the two bounds of
    `comparison_step_sub_le_envDefect_one`: if at every tilt of `[0, 1]` the shift of the mean
    of the energy between the two tilted boxes is at most `Λ (exp D - 1)`, `D` the comparison
    of the two tilted coarse weights, then

    `1 - exp (-(A(y'; 2N) - (2 κ_h - κ_f))) ≤ (1 - exp (-A(y; N))) exp Λ`. -/
theorem comparison_step_mul_law_of_tilt_mean_shift {s : G → ℝ} (hs : Continuous s)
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
    (hEfc : Continuous Ef) {κh κf Λ : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltMean G (coarseBoltzmann4D G Qh s y) Eh t -
          tiltMean G (coarseBoltzmann4D G Qf s y) Ef t ≤
        Λ * (Real.exp (envDefect G (coarseBoltzmann4D G Qh s y) Eh
          (coarseBoltzmann4D G Qf s y) Ef t) - 1)) :
    1 - Real.exp (-(swapDefect4D G s y' (2 * N) - (2 * κh - κf))) ≤
      (1 - Real.exp (-swapDefect4D G s y N)) * Real.exp Λ := by
  obtain ⟨hCQh, hCQf, hC0h, hC0f, -, -, hZh, hZf⟩ :=
    coarse_pair_facts hs y N hQh hQhn hQh0 hQf hQfn hQf0
  have key := one_sub_exp_neg_envDefect_le_mul_exp G hCQh hEhc hC0h hZh hCQf hEfc hC0f hZf hbd
  rw [envDefect_zero_eq_swapDefect4D hs hy N hQh hQhn hQf hQfn Eh Ef] at key
  have hsub := comparison_step_sub_le_envDefect_one hs hy hy' N hKh hKhn hKf hKfn hQh hQhn
    hQh0 hQf hQfn hQf0 hEhc hEfc hup hlo
  have hexp : Real.exp (-envDefect G (coarseBoltzmann4D G Qh s y) Eh
        (coarseBoltzmann4D G Qf s y) Ef 1) ≤
      Real.exp (-(swapDefect4D G s y' (2 * N) - (2 * κh - κf))) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **The relative law of the step.** With the kernels and the two bounds of
    `comparison_step_sub_le_envDefect_one`, `1 - exp (-A(y; N)) ≤ w`, `0 < w < 1`, `κ < κ'`,
    `0 ≤ κ'` and `w ^ exp (-κ') ≤ ū`: if at every tilt of `[0, 1)` where the comparison `D` of
    the two tilted coarse weights is positive and `1 - exp (-D) ≤ ū` the shift of the mean of
    the energy between the two tilted boxes is at most `κ relRate D`, then

    `1 - exp (-(A(y'; 2N) - (2 κ_h - κ_f))) ≤ w ^ exp (-κ')`. -/
theorem comparison_step_rpow_law_of_relative_shift {s : G → ℝ} (hs : Continuous s)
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
    (hEfc : Continuous Ef) {κh κf w κ κ' ū : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V)
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-swapDefect4D G s y N) ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hū : w ^ Real.exp (-κ') ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < envDefect G (coarseBoltzmann4D G Qh s y) Eh (coarseBoltzmann4D G Qf s y) Ef t →
      1 - Real.exp (-envDefect G (coarseBoltzmann4D G Qh s y) Eh
        (coarseBoltzmann4D G Qf s y) Ef t) ≤ ū →
      2 * tiltMean G (coarseBoltzmann4D G Qh s y) Eh t -
          tiltMean G (coarseBoltzmann4D G Qf s y) Ef t ≤
        κ * relRate (envDefect G (coarseBoltzmann4D G Qh s y) Eh
          (coarseBoltzmann4D G Qf s y) Ef t)) :
    1 - Real.exp (-(swapDefect4D G s y' (2 * N) - (2 * κh - κf))) ≤ w ^ Real.exp (-κ') := by
  obtain ⟨hCQh, hCQf, hC0h, hC0f, -, -, hZh, hZf⟩ :=
    coarse_pair_facts hs y N hQh hQhn hQh0 hQf hQfn hQf0
  have h0' : 1 - Real.exp (-envDefect G (coarseBoltzmann4D G Qh s y) Eh
      (coarseBoltzmann4D G Qf s y) Ef 0) ≤ w := by
    rw [envDefect_zero_eq_swapDefect4D hs hy N hQh hQhn hQf hQfn Eh Ef]
    exact h0
  have key := one_sub_exp_neg_envDefect_le_rpow G hCQh hEhc hC0h hZh hCQf hEfc hC0f hZf hw0
    hw1 h0' hκ hκ' hū h
  have hsub := comparison_step_sub_le_envDefect_one hs hy hy' N hKh hKhn hKf hKfn hQh hQhn
    hQh0 hQf hQfn hQf0 hEhc hEfc hup hlo
  have hexp : Real.exp (-envDefect G (coarseBoltzmann4D G Qh s y) Eh
        (coarseBoltzmann4D G Qf s y) Ef 1) ≤
      Real.exp (-(swapDefect4D G s y' (2 * N) - (2 * κh - κf))) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **The step to the bar from a relative bound of the shift of the mean.** With the kernels
    and the two bounds of `comparison_step_sub_le_envDefect_one` and `2 κ_h - κ_f ≤ 0`: let
    `A(y; N) ≤ w`, `0 < w < 1`, `κ < κ'`, `0 ≤ κ'` and `w ^ exp (-κ') ≤ 1/46`. If at every tilt
    of `[0, 1)` where the comparison `D` of the two tilted coarse weights is positive and
    `1 - exp (-D) ≤ 1/46` the shift of the mean of the energy between the two tilted boxes is
    at most `κ relRate D`, then `A(y'; 2N) ≤ 1/45`. -/
theorem swapDefect4D_le_of_relative_shift {s : G → ℝ} (hs : Continuous s)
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
    (hEfc : Continuous Ef) {κh κf w κ κ' : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V)
    (hconst : 2 * κh - κf ≤ 0)
    (hw0 : 0 < w) (hw1 : w < 1) (hcold : swapDefect4D G s y N ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hbud : w ^ Real.exp (-κ') ≤ 1 / 46)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < envDefect G (coarseBoltzmann4D G Qh s y) Eh (coarseBoltzmann4D G Qf s y) Ef t →
      1 - Real.exp (-envDefect G (coarseBoltzmann4D G Qh s y) Eh
        (coarseBoltzmann4D G Qf s y) Ef t) ≤ 1 / 46 →
      2 * tiltMean G (coarseBoltzmann4D G Qh s y) Eh t -
          tiltMean G (coarseBoltzmann4D G Qf s y) Ef t ≤
        κ * relRate (envDefect G (coarseBoltzmann4D G Qh s y) Eh
          (coarseBoltzmann4D G Qf s y) Ef t)) :
    swapDefect4D G s y' (2 * N) ≤ 1 / 45 := by
  have hc : 1 - Real.exp (-swapDefect4D G s y N) ≤ w := by
    have := Real.add_one_le_exp (-swapDefect4D G s y N)
    linarith
  have key := comparison_step_rpow_law_of_relative_shift hs hy hy' N hKh hKhn hKf hKfn hQh
    hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hup hlo hw0 hw1 hc hκ hκ' hbud h
  have h45 := le_of_one_sub_exp_neg_le_one_div_46 (le_trans key hbud)
  linarith

end Steps

/-! ## Part 3. Wilson's weights at the side `2N` -/

section Wilson

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step to the bar from two bounds against Wilson's weight and a relative bound of the
    shift of the mean.** At the even side `2N`, on the boxes `cons4 (2N) (slice4 N)` and
    `cons4 (4N) (slice4 N)`: let `P_h`, `P_f` have the totals of the two boxes of the side `4N`
    at `y'`, with `P_h ≤ exp (κ_h + E_h) W`, `exp (κ_f + E_f) W ≤ P_f`, `W` Wilson's weight at
    `y`, and `2 κ_h - κ_f ≤ 0`. Let `A(y; 2N) ≤ w`, `0 < w < 1`, `κ < κ'`, `0 ≤ κ'` and
    `w ^ exp (-κ') ≤ 1/46`. If at every tilt of `[0, 1)` where the comparison `D` of the weights
    `W exp (t E_h)`, `W exp (t E_f)` is positive and `1 - exp (-D) ≤ 1/46` the shift of the mean
    of the energy between the two tilted boxes is at most `κ relRate D`, then
    `A(y'; 4N) ≤ 1/45`. -/
theorem swapDefect4D_le_of_energy_bounds_and_relative_shift {d : ℕ}
    (R : ContUnitaryRep G d) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf w κ κ' : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hconst : 2 * κh - κf ≤ 0)
    (hw0 : 0 < w) (hw1 : w < 1) (hcold : swapDefect4D G (charPlaq G R) y (2 * N) ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hbud : w ^ Real.exp (-κ') ≤ 1 / 46)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
        (wilsonBoltzmann4D (charPlaq G R) y) Ef t →
      1 - Real.exp (-envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
        (wilsonBoltzmann4D (charPlaq G R) y) Ef t) ≤ 1 / 46 →
      2 * tiltMean G (wilsonBoltzmann4D (charPlaq G R) y) Eh t -
          tiltMean G (wilsonBoltzmann4D (charPlaq G R) y) Ef t ≤
        κ * relRate (envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
          (wilsonBoltzmann4D (charPlaq G R) y) Ef t)) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤ 1 / 45 := by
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
  rw [Real.log_div pJh.ne' hZh.ne', Real.log_div pJf.ne' hZf.ne'] at hstep
  have e2 := swapDefect4D_eq_logs (G := G) (charPlaq G R) hy (2 * N)
  rw [← h1h, ← h1f] at e2
  have hD0 : envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
      (wilsonBoltzmann4D (charPlaq G R) y) Ef 0 =
      swapDefect4D G (charPlaq G R) y (2 * N) := by
    rw [envDefect_zero]
    exact e2.symm
  have hD1 := envDefect_one G (wilsonBoltzmann4D (charPlaq G R) y) Eh
    (wilsonBoltzmann4D (charPlaq G R) y) Ef
  have hc : 1 - Real.exp (-envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
      (wilsonBoltzmann4D (charPlaq G R) y) Ef 0) ≤ w := by
    rw [hD0]
    have := Real.add_one_le_exp (-swapDefect4D G (charPlaq G R) y (2 * N))
    linarith
  have key := one_sub_exp_neg_envDefect_le_rpow G hWh hEh hW0h hZh hWf hEf hW0f hZf hw0 hw1
    hc hκ hκ' hbud h
  have h45 := le_of_one_sub_exp_neg_le_one_div_46 (le_trans key hbud)
  linarith

end Wilson

/-! ## Part 4. The gap -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from a relative bound of the shift of the mean along the tilt of two energies,
    asked where the colder box is deep cold.** Let `(G, L)` be a compact connected simple Lie
    group, `M > 0` a base side, `a_UV > 0` a spacing, `Δ > 0` a shift and `J` any function of
    the side, `K = 2 ^ J N · N`. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a coupling `β_c` of
    `[0, β_f - Δ]` such that, if the box of the side `2K` at `β_c` is at most
    `deepBar (J N + 1)`, there are block kernels `K_h, K_f` of unit integral from the boxes of
    the side `4K` to the boxes of the side `2K`, further kernels `Q_h, Q_f ≥ 0` of unit
    integral to two coarser boxes, continuous energies `E_h`, `E_f`, constants `κ_h`, `κ_f`
    with `2 κ_h - κ_f ≤ 0` and a rate `κ ≥ 0` with `exp κ < 2 ^ J N + 1`, with

    `P_h ≤ exp (κ_h + E_h) C_h`,   `exp (κ_f + E_f) C_f ≤ P_f`,

    and, at every tilt of `[0, 1)` where the comparison `D` of the weights `C_h exp (t E_h)`,
    `C_f exp (t E_f)` is positive and `1 - exp (-D) ≤ 1/46`,

    `2 ⟨E_h⟩_t - ⟨E_f⟩_t ≤ κ relRate D`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relative_shift_where_cold_at_a_depth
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
            (κh κf κ : ℝ),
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
            2 * κh - κf ≤ 0 ∧ 0 ≤ κ ∧ Real.exp κ < 2 ^ J N + 1 ∧
            (∀ t ∈ Set.Ico (0 : ℝ) 1,
              0 < envDefect G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c) Eh
                (coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c) Ef t →
              1 - Real.exp (-envDefect G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c) Eh
                (coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c) Ef t) ≤ 1 / 46 →
              2 * tiltMean G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c) Eh t -
                  tiltMean G (coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c) Ef t ≤
                κ * relRate (envDefect G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c) Eh
                  (coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c) Ef t)))) :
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
  obtain ⟨Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, κ,
    hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hup, hlo, hconst,
    hκ0, hκJ, hrel⟩ := hT hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by linarith
  have hpow : (0 : ℝ) < 2 ^ J N + 1 := by positivity
  have hκ'e : Real.exp (Real.log ((2 : ℝ) ^ J N + 1)) = 2 ^ J N + 1 := Real.exp_log hpow
  have hκlt : κ < Real.log ((2 : ℝ) ^ J N + 1) := by
    apply Real.exp_lt_exp.mp
    rw [hκ'e]
    exact hκJ
  have hd0 := deepBar_pos (J N + 1)
  have hd1 : deepBar (J N + 1) < 1 := by
    have := deepBar_le (J N + 1)
    linarith
  have hbud := deepBar_succ_rpow_le (J N) (x := Real.log ((2 : ℝ) ^ J N + 1)) hκ'e.le
  exact swapDefect4D_le_of_relative_shift hs h1 hy' (2 * (2 ^ J N * N)) hKh hKhn hKf hKfn hQh
    hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hup hlo hconst hd0 hd1 hcold hκlt (by linarith) hbud hrel

end Simple

end

end Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
