/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

/-!
# The step from terms of slabs with the curvature of the tilt of the two energies

Namespace `Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D`.

On Wilson's weights and for any carried weights `P_h`, `P_f` of the two boxes: with the two
bounds `P_h ≤ exp (κ_h + E_h) W` and `exp (κ_f + E_f) W ≤ P_f`, the step of the comparison holds
with the slope at tilt zero `2 ⟨E_h⟩ - ⟨E_f⟩` and half a bound `w` of the curvature of the tilt of
the two energies, `2 Var_t (E_h) - Var_t (E_f)`, the variances under `W exp (t E_h)` and
`W exp (t E_f)`, `t` in `[0, 1]`. Both boxes stand in the second-order part. For energies that
are sums of terms of slabs the slope at tilt zero is paid by the reading of the box of half the
side.

* `tiltMean_wilson_zero`: the mean at tilt zero of Wilson's weight is Wilson's mean.
* `comparison_step_le_of_energy_bounds_slope_and_curvature`: for any two continuous energies,
  `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + (2 ⟨E_h⟩ - ⟨E_f⟩) + w / 2`.
* `comparison_step_le_of_slab_terms_and_curvature`: for sums of terms of slabs,
  `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1) + w / 2`.
* `SlabTermCurvatureStep`, `swapDefect4D_le_of_slabTermCurvatureStep`: the data, the bound of
  the curvature and the budget `2 κ_h - κ_f + (∑ C i) σ + w / 2 ≤ δ` as one statement.
* `simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_where_cold_at_a_depth`: for
  every compact connected simple Lie group, cold boxes at unbounded couplings, the mass gap
  `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence, from that statement
  at the half side `K = 2 ^ J N · N` with the factor `516 deepBar (J N)` and the budget
  `1 / 45 - deepBar (J N + 1)`, asked only where the boxes of the sides `K` and `2K` at the
  colder coupling read at most `deepBar (J N)` and `deepBar (J N + 1)`:

  `2 κ_h - κ_f + 516 (∑ C i) deepBar (J N) + w / 2 + deepBar (J N + 1) ≤ 1 / 45`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D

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
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.SlabTwoSliceReduction4D (slabClosed)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
open Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

noncomputable section

/-! ## Part 1. The step from the slope at tilt zero and the curvature of the tilt -/

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean at tilt zero of Wilson's weight is Wilson's mean.** -/
lemma tiltMean_wilson_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (y : ℝ)
    (E : (Link4D N → G) → ℝ) :
    tiltMean G (wilsonBoltzmann4D s y) E 0 = ymExpect4D G s y N E := by
  rw [tiltMean_zero]
  rfl

/-- **The step from two bounds against Wilson's weight, the slope at tilt zero and the
    curvature of the tilt of the two energies.** At the even side `2N`, on the boxes
    `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`: let `P_h`, `P_f` have the totals of the
    two boxes of the side `4N` at `y'`, and let `E_h`, `E_f` be continuous. If
    `P_h ≤ exp (κ_h + E_h) W` and `exp (κ_f + E_f) W ≤ P_f` at every configuration, `W` Wilson's
    weight at `y`, and for every `t` of `[0, 1]` twice the variance of `E_h` under
    `W exp (t E_h)` less the variance of `E_f` under `W exp (t E_f)` is at most `w`, then

    `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + (2 ⟨E_h⟩ - ⟨E_f⟩) + w / 2`,

    the two means under Wilson's measure at `y`. -/
theorem comparison_step_le_of_energy_bounds_slope_and_curvature {d : ℕ}
    (R : ContUnitaryRep G d) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf w : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltVar G (wilsonBoltzmann4D (charPlaq G R) y) Eh t -
        tiltVar G (wilsonBoltzmann4D (charPlaq G R) y) Ef t ≤ w) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf + (2 * ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh -
          ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N)) Ef) + w / 2) := by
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
  have htilt := two_log_tiltMom_sub_le_of_curvature G hWh hEh hW0h hZh hWf hEf hW0f hZf hw
  rw [tiltMom_zero_at_one G (wilsonBoltzmann4D (charPlaq G R) y) Eh,
    tiltMom_zero_at_zero G (wilsonBoltzmann4D (charPlaq G R) y) Eh,
    tiltMom_zero_at_one G (wilsonBoltzmann4D (charPlaq G R) y) Ef,
    tiltMom_zero_at_zero G (wilsonBoltzmann4D (charPlaq G R) y) Ef,
    tiltMean_wilson_zero G y Eh, tiltMean_wilson_zero G y Ef] at htilt
  rw [Real.log_div pJh.ne' hZh.ne', Real.log_div pJf.ne' hZf.ne'] at hstep
  linarith

/-- **The step from terms of slabs with the curvature of the tilt of the two energies.** At
    the even side `2N`: let `P_h`, `P_f` have the totals of the two boxes of the side `4N` at
    `y'`, let `F i`, `i ∈ S`, be finitely many continuous gauge-invariant functions of the half
    box, each reading only a closed slab of `n i + 1 ≤ N` layers, with `|F i| ≤ C i`, and suppose
    `P_h ≤ exp (κ_h + E_h) W` and `exp (κ_f + E_f) W ≤ P_f` at every configuration, `E_h = ∑ F i`
    and `E_f = ∑ (F i at p i + F i at p' i)`, `W` Wilson's weight at `y`. If twice the variance
    of `E_h` under `W exp (t E_h)` less the variance of `E_f` under `W exp (t E_f)` is at most
    `w` for every `t` of `[0, 1]`, and `r ≤ 1/40` is a bound of the comparison of the side `N`
    at `y`, then

    `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1) + w / 2`. -/
theorem comparison_step_le_of_slab_terms_and_curvature {d : ℕ} (R : ContUnitaryRep G d)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] {r : ℝ} (hr : swapDefect4D G (charPlaq G R) y N ≤ r)
    (hr40 : r ≤ 1 / 40)
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    {ι : Type*} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (q : ι → ZMod (2 * N)) (p p' : ι → ZMod (2 * (2 * N)))
    (F : ι → (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ) (hF : ∀ i ∈ S, Continuous (F i))
    (hloc : ∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂)
    (hgauge : ∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G), F i (gaugeTransform4D γ U) = F i U)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ U, |F i U| ≤ C i) {κh κf w : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, F i V) *
      wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + ∑ i ∈ S,
        (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
          (fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦ ∑ i ∈ S, F i V) t -
        tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
          (fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
            ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) t ≤
        w) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf + 6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) + w / 2) := by
  have hEh : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦ ∑ i ∈ S, F i V :=
    continuous_finsetSum S hF
  have hEf : Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V)) :=
    continuous_finsetSum S fun i hi ↦
      ((hF i hi).comp (continuous_pullConfig (q i) (p i))).add
        ((hF i hi).comp (continuous_pullConfig (q i) (p' i)))
  have h := comparison_step_le_of_energy_bounds_slope_and_curvature G R hy hy' N hIh hIf hEh
    hEf hup hlo hw
  have hfirst := abs_le.mp (abs_two_mul_mean_sub_mean_of_slab_terms G R hy N hr hr40 S n hn q
    p p' F hF hloc hgauge C hC)
  linarith [h, hfirst.2]

end Step

/-! ## Part 2. The form as one statement, and the gap along the last cold couplings -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step from terms of slabs with the curvature of the tilt, as one statement.** At the
    half side `K`, on the boxes `cons4 (2K) (slice4 K)` and `cons4 (4K) (slice4 K)`: there are
    functions `P_h`, `P_f` with the totals of the two boxes of the side `4K` at `y'`, finitely
    many continuous gauge-invariant functions `F i` of the half box, each reading only the
    closed slab of the slices `q i, …, q i + n i + 1`, `n i + 1 ≤ K`, with `|F i| ≤ C i`,
    constants `κ_h`, `κ_f` and a number `w` with

    `P_h ≤ exp (κ_h + ∑ F i) W`,
    `exp (κ_f + ∑ (F i at p i + F i at p' i)) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`, twice the variance of `E_h = ∑ F i`
    under `W exp (t E_h)` less the variance of `E_f = ∑ (F i at p i + F i at p' i)` under
    `W exp (t E_f)` at most `w` for every `t` of `[0, 1]`, and

    `2 κ_h - κ_f + (∑ C i) σ + w / 2 ≤ δ`. -/
def SlabTermCurvatureStep {d : ℕ} (R : ContUnitaryRep G d) (y y' σ δ : ℝ) (K : ℕ) [NeZero K]
    [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (Ph : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ)
    (Pf : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ)
    (ι : Type) (S : Finset ι) (n : ι → ℕ) (q : ι → ZMod (2 * K))
    (p p' : ι → ZMod (2 * (2 * K)))
    (F : ι → (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ) (C : ι → ℝ) (κh κf w : ℝ),
    (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K)))) ∧
    (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K)))) ∧
    (∀ i ∈ S, n i + 1 ≤ K) ∧
    (∀ i ∈ S, Continuous (F i)) ∧
    (∀ i ∈ S, ∀ U₁ U₂ : Link4D (cons4 (2 * K) (slice4 K)) → G,
      (∀ e : Link4D (cons4 (2 * K) (slice4 K)), slabClosed (q i) (n i + 1) e → U₁ e = U₂ e) →
        F i U₁ = F i U₂) ∧
    (∀ i ∈ S, ∀ (γ : Site4D (cons4 (2 * K) (slice4 K)) → G)
      (U : Link4D (cons4 (2 * K) (slice4 K)) → G), F i (gaugeTransform4D γ U) = F i U) ∧
    (∀ i ∈ S, ∀ U, |F i U| ≤ C i) ∧
    (∀ V, Ph V ≤ Real.exp (κh + ∑ i ∈ S, F i V) * wilsonBoltzmann4D (charPlaq G R) y V) ∧
    (∀ V, Real.exp (κf + ∑ i ∈ S,
        (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) *
      wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
          (fun V : Link4D (cons4 (2 * K) (slice4 K)) → G ↦ ∑ i ∈ S, F i V) t -
        tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
          (fun V : Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G ↦
            ∑ i ∈ S, (F i (pullConfig (q i) (p i) V) + F i (pullConfig (q i) (p' i) V))) t ≤
        w) ∧
    2 * κh - κf + (∑ i ∈ S, C i) * σ + w / 2 ≤ δ

/-- **The statement gives the comparison of the doubled side.** Where the box of the side `K`
    at `y` reads at most `r ≤ 1/40` and `6 (exp (43 r) - 1) ≤ σ`, the step from terms of slabs
    with the curvature of the tilt, the factor `σ` and the budget `δ` gives
    `A(y'; 4K) ≤ A(y; 2K) + δ`. -/
theorem swapDefect4D_le_of_slabTermCurvatureStep {d : ℕ} (R : ContUnitaryRep G d)
    {y y' σ δ r : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) y K ≤ r) (hr40 : r ≤ 1 / 40)
    (hσ : 6 * (Real.exp (43 * r) - 1) ≤ σ) (h : SlabTermCurvatureStep R y y' σ δ K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) y (2 * K) + δ := by
  obtain ⟨Ph, Pf, ι, S, n, q, p, p', F, C, κh, κf, w, hIh, hIf, hn, hF, hloc, hgauge, hC, hup,
    hlo, hw, hbud⟩ := h
  have hstep := comparison_step_le_of_slab_terms_and_curvature G R hy hy' K hr hr40 hIh hIf S
    n hn q p p' F hF hloc hgauge C hC hup hlo hw
  have hc0 : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi ↦
    (abs_nonneg _).trans (hC i hi (fun _ ↦ 1))
  have hfirst := mul_le_mul_of_nonneg_left hσ hc0
  linarith

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step from terms of slabs with the curvature of the tilt of the two
    energies, asked where the colder boxes are deep cold.** Let `(G, L)` be a compact connected
    simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing, `Δ > 0` a shift and `J` any
    function of the side. Suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and
    every side `N ≥ 32 · 13728` there is a colder coupling `β_c` of `[0, β_f - Δ]` such that,
    where the boxes of the sides `K = 2 ^ J N · N` and `2K` at `β_c` read at most `deepBar (J N)`
    and `deepBar (J N + 1)`, the statement holds at the half side `K` with the factor
    `516 deepBar (J N)` and the budget `1 / 45 - deepBar (J N + 1)`, that is

    `2 κ_h - κ_f + 516 (∑ C i) deepBar (J N) + w / 2 + deepBar (J N + 1) ≤ 1 / 45`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 ^ J N * N) ≤ deepBar (J N) →
          swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          SlabTermCurvatureStep L.carrier.rep β_c β_f (516 * deepBar (J N))
            (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_two_deep_step_below L J hΔ ?_
    intro β_f N hN hβ
    have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
    have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
    have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
    have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
      ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
    obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcoldK hcold ↦ ?_⟩
    have hT := hS hcoldK hcold
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcoldK hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hbar := deepBar_le (J N)
    have hpos := deepBar_pos (J N)
    have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
    have hσ : 6 * (Real.exp (43 * deepBar (J N)) - 1) ≤ 516 * deepBar (J N) := by linarith
    have hw := swapDefect4D_le_of_slabTermCurvatureStep L.carrier.rep h1 hy' (2 ^ J N * N)
      hcoldK (by linarith) hσ hT
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Simple

end

end Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D
