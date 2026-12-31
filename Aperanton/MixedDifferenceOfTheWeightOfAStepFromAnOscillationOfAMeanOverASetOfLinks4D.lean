/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
/-!
# The mixed difference of the weight of a step from an oscillation of a mean over a set

Namespace
`Aperanton.MixedDifferenceOfTheWeightOfAStepFromAnOscillationOfAMeanOverASetOfLinks4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`setKernelRatio`, `stepLaw` and their rules, `stepSetCondExpectW_tower`,
`stepSetCondExpectW_pull_out_off_set`, `stepSetCondExpectW_true_eq`,
`weightCondFluctExpect_kernel_ratio`, `setKernelRatio_bounds_of_kernel_bounds`,
`exists_range_of_oscillation`, `abs_log_stepStapledWeight_fourPoint_le` of the set 1222nw (the
tower of the mean over a set at any fine weight and the passage to the whole weight of a
step); `stepSetCondExpectW` of root 2591; `stepStapledWeight` of root 491;
`weightCondFluctExpect` of root 845; `stapledBlockKer` of root 469.

## What it proves

`W` is a continuous positive function of the fine field, `S` a set of fine links,
`Z V = stepStapledWeight G s a W V`, and `V00`, `V10`, `V01`, `V11` four coarse fields with
`ker (·, V11) ker (·, V00) = ker (·, V10) ker (·, V01)` at every fine field, such that the
quotient `ker (·, V01) / ker (·, V00)` does not read the links of `S`.

1. `abs_log_sub_log_sub_log_le_of_abs_sub_mul_le`: for positive `A`, `B`, `C` with
   `|A - C B| ≤ δ (C B)` and `0 ≤ δ ≤ 1/2`: `|log A - log B - log C| ≤ 2 δ`.
2. `abs_integral_mul_sub_integral_mul_integral_le`: THE COVARIANCE FROM CENTRED BOUNDS. Under a
   probability measure, with `|q - 1| ≤ b` and `|R - r0| ≤ osc` everywhere:
   `|∫ q R - (∫ q) (∫ R)| ≤ 2 b osc`.
3. `setKernelRatio_range_of_kernel_range`: if the kernel at `Vp` lies between `exp (-K₁)` and
   `exp K₁` times the kernel at `V0` at every fine field, the quotient of every set from `V0`
   to `Vp` lies between `exp (-K₁)` and `exp K₁` at every outside.
4. `weightCondFluctExpect_mul_setKernelRatio`: the mean of one step at `V00` of
   `ker (·, V01) / ker (·, V00)` times the quotient of the set from `V00` to `V10` is
   `Z V11 / Z V00`.
5. `abs_log_stepStapledWeight_fourPoint_le_of_oscillation`: THE LINEAR FORM. If the quotient of
   the set from `V00` to `V10` is at least `exp (-K₁)` and its values at any two outsides
   differ by at most `osc`, `2 osc exp K₁ ≤ 1`:
   `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 4 osc exp K₁`.
6. `abs_log_stepStapledWeight_fourPoint_le_of_oscillation_and_ranges`: THE BILINEAR FORM. If
   the kernel at `V10` lies between `exp (-Ku)` and `exp Ku` times the kernel at `V00`, the
   kernel at `V01` between `exp (-Kv)` and `exp Kv` times it, and the values of the quotient
   of the set from `V00` to `V10` at any two outsides differ by at most `osc`, then with
   `δ = 2 osc (exp Kv - 1) exp (Ku + Kv) ≤ 1/2`:
   `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 δ`.

## The row

The set 1222nw holds the mixed difference of the four weights from a two-sided RATIO
`exp (± ε)` of the quotient of a set over the outsides: `2 ε`. A pin over selected annuli
(root 1696 at Wilson's weight) gives an OSCILLATION of a mean over a set over the outsides,
`2 B (1/2)^J` for a pickup within `B` of a constant. Statement 5 turns the oscillation into
the ratio; its bound is linear in the oscillation, hence in the first-order size of the
pickup of ONE of the two displacements, and uniform in the other: the shape of the force
constants of a change of the exterior (`ExpLayerForceLipOn` of root 925). Statement 6 centres
the second kernel quotient as well: the covariance of `ker (·, V01) / ker (·, V00)` with the
quotient of the set is at most `2 (exp Kv - 1) osc`, so the mixed difference is of the order
of the PRODUCT of the first-order sizes of the two displacements times the decay of the pin:
the shape of the couplings of two shells (`ExpLayerCrossLipOn` of root 925).

## The constants at the values the hypotheses force

With the kernel bounds `K₁ = |a| ‖1‖ Σ ‖ρ (w ℓ) - 1‖` of root 2392 for a right move `w` and a
pin `osc ≤ 2 (exp Ku - 1) (1/2)^J`: statement 5 gives `8 (exp Ku - 1) exp Ku (1/2)^J`, about
`8 Ku (1/2)^J`; statement 6 gives `8 (exp Ku - 1) (exp Kv - 1) exp (Ku + Kv) (1/2)^J`, about
`8 Ku Kv (1/2)^J`. The condition `δ ≤ 1/2` holds once `Ku Kv (1/2)^J` is below `1/16` with
the exponentials near one.

## The controls

`V10 = V00`, `V11 = V01`: the quotient of the set is one at every outside, `osc = 0` is
admitted and both statements read `0 ≤ 0`. `V01 = V00`, `V11 = V10`: `Kv = 0` is admitted in
statement 6 and it reads `0 ≤ 0`, while statement 5 keeps `4 osc exp K₁`: the bilinear form
reads the zero displacement at the second place. Statement 2 with `q = 1`: `b = 0` and both
sides are zero.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem): the couplings `(ℓ₀, γ)` of two shells and the force constants
`(Λ₀, γ)` of a change of the exterior of the chart potential `stepChartPot` (root 2591) of a
level whose weight is `stepStapledWeight a' W_above`, which roots 2536, 2586 and 2599 take as
hypotheses; for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`abs_log_sub_log_sub_log_le_of_abs_sub_mul_le`;
`abs_integral_mul_sub_integral_mul_integral_le`; `setKernelRatio_range_of_kernel_range`;
`weightCondFluctExpect_mul_setKernelRatio`;
`abs_log_stepStapledWeight_fourPoint_le_of_oscillation`;
`abs_log_stepStapledWeight_fourPoint_le_of_oscillation_and_ranges`.

## The domain of the statements

Statements 1 and 2: real numbers; every probability measure on every measurable space.
Statements 3 to 6: every compact second countable Hausdorff group with its Haar probability,
every continuous plaquette function, every sharpness, every pair of lattices, every decidable
set of fine links, continuous positive fine weights.
-/

set_option autoImplicit false

namespace Aperanton.MixedDifferenceOfTheWeightOfAStepFromAnOscillationOfAMeanOverASetOfLinks4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D

/-! ## Section 1. Two facts of real numbers and one of a probability measure -/

/-- For three positive numbers with `|A - C B| ≤ δ (C B)` and `0 ≤ δ ≤ 1/2`:
    `|log A - log B - log C| ≤ 2 δ`. -/
theorem abs_log_sub_log_sub_log_le_of_abs_sub_mul_le {A B C δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (h : |A - C * B| ≤ δ * (C * B)) :
    |Real.log A - Real.log B - Real.log C| ≤ 2 * δ := by
  have hCB : 0 < C * B := mul_pos hC hB
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have h1δ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have hup : A ≤ (1 + δ) * (C * B) := by
    have e : (1 + δ) * (C * B) = C * B + δ * (C * B) := by ring
    linarith
  have hdn : (1 - δ) * (C * B) ≤ A := by
    have e : (1 - δ) * (C * B) = C * B - δ * (C * B) := by ring
    linarith
  have l1 := Real.log_le_log hA hup
  have l2 := Real.log_le_log (mul_pos h1δ hCB) hdn
  rw [Real.log_mul h1pδ.ne' hCB.ne', Real.log_mul hC.ne' hB.ne'] at l1
  rw [Real.log_mul h1δ.ne' hCB.ne', Real.log_mul hC.ne' hB.ne'] at l2
  have l3 : Real.log (1 + δ) ≤ δ := by
    have h3 := Real.log_le_sub_one_of_pos h1pδ
    linarith
  have l4 : -(2 * δ) ≤ Real.log (1 - δ) := by
    have h5 : 1 / (1 - δ) ≤ 1 + 2 * δ := by
      rw [div_le_iff₀ h1δ]
      nlinarith [mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)]
    have h6 := Real.log_le_sub_one_of_pos (div_pos one_pos h1δ)
    rw [Real.log_div one_ne_zero h1δ.ne', Real.log_one] at h6
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **THE COVARIANCE OF TWO FUNCTIONS FROM THEIR CENTRED BOUNDS.** Under a probability measure,
    for integrable `q`, `R` with integrable product, `|q - 1| ≤ b` and `|R - r0| ≤ osc`
    everywhere: `|∫ q R - (∫ q) (∫ R)| ≤ 2 b osc`. -/
theorem abs_integral_mul_sub_integral_mul_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {q R : Ω → ℝ} (hq : Integrable q μ)
    (hR : Integrable R μ) (hqR : Integrable (fun ω ↦ q ω * R ω) μ) {b osc r0 : ℝ}
    (hqb : ∀ ω, |q ω - 1| ≤ b) (hRo : ∀ ω, |R ω - r0| ≤ osc) :
    |(∫ ω, q ω * R ω ∂μ) - (∫ ω, q ω ∂μ) * (∫ ω, R ω ∂μ)| ≤ 2 * b * osc := by
  have hc : ∀ c : ℝ, ∫ _ω : Ω, c ∂μ = c := fun c ↦ by simp
  have hi_φ : Integrable (fun ω ↦ q ω - 1) μ := hq.sub (integrable_const 1)
  have hi_γ : Integrable (fun ω ↦ R ω - r0) μ := hR.sub (integrable_const r0)
  have hi_rφ : Integrable (fun ω ↦ r0 * (q ω - 1)) μ := hi_φ.const_mul r0
  have hi_γr : Integrable (fun ω ↦ (R ω - r0) + r0) μ := hi_γ.add (integrable_const r0)
  have hi_rest : Integrable (fun ω ↦ r0 * (q ω - 1) + ((R ω - r0) + r0)) μ := hi_rφ.add hi_γr
  have hi_φγ : Integrable (fun ω ↦ (q ω - 1) * (R ω - r0)) μ := by
    have e : (fun ω ↦ (q ω - 1) * (R ω - r0)) =
        fun ω ↦ q ω * R ω - (r0 * (q ω - 1) + ((R ω - r0) + r0)) := funext fun ω ↦ by ring
    rw [e]
    exact hqR.sub hi_rest
  -- the integrals of the centred functions
  have sφ : ∫ ω, (q ω - 1) ∂μ = (∫ ω, q ω ∂μ) - 1 := by
    rw [integral_sub hq (integrable_const 1), hc 1]
  have sγ : ∫ ω, (R ω - r0) ∂μ = (∫ ω, R ω ∂μ) - r0 := by
    rw [integral_sub hR (integrable_const r0), hc r0]
  -- the integral of the product through the centred functions
  have sqR : ∫ ω, q ω * R ω ∂μ = (∫ ω, (q ω - 1) * (R ω - r0) ∂μ) +
      (r0 * ((∫ ω, q ω ∂μ) - 1) + (((∫ ω, R ω ∂μ) - r0) + r0)) := by
    have e : (fun ω ↦ q ω * R ω) =
        fun ω ↦ (q ω - 1) * (R ω - r0) + (r0 * (q ω - 1) + ((R ω - r0) + r0)) :=
      funext fun ω ↦ by ring
    rw [e, integral_add hi_φγ hi_rest, integral_add hi_rφ hi_γr, integral_const_mul, sφ,
      integral_add hi_γ (integrable_const r0), sγ, hc r0]
  -- the bounds of the three integrals
  have hb0 : ∀ ω, 0 ≤ b := fun ω ↦ (abs_nonneg _).trans (hqb ω)
  have bφγ : |∫ ω, (q ω - 1) * (R ω - r0) ∂μ| ≤ b * osc := by
    have h1 := abs_integral_le_integral_abs (μ := μ) (f := fun ω ↦ (q ω - 1) * (R ω - r0))
    have h2 : ∫ ω, |(q ω - 1) * (R ω - r0)| ∂μ ≤ ∫ _ω : Ω, b * osc ∂μ :=
      integral_mono hi_φγ.abs (integrable_const _) fun ω ↦ by
        change |(q ω - 1) * (R ω - r0)| ≤ b * osc
        rw [abs_mul]
        exact mul_le_mul (hqb ω) (hRo ω) (abs_nonneg _) (hb0 ω)
    rw [hc (b * osc)] at h2
    exact h1.trans h2
  have bφ : |(∫ ω, q ω ∂μ) - 1| ≤ b := by
    rw [← sφ]
    have h1 := abs_integral_le_integral_abs (μ := μ) (f := fun ω ↦ q ω - 1)
    have h2 : ∫ ω, |q ω - 1| ∂μ ≤ ∫ _ω : Ω, b ∂μ :=
      integral_mono hi_φ.abs (integrable_const _) fun ω ↦ hqb ω
    rw [hc b] at h2
    exact h1.trans h2
  have bγ : |(∫ ω, R ω ∂μ) - r0| ≤ osc := by
    rw [← sγ]
    have h1 := abs_integral_le_integral_abs (μ := μ) (f := fun ω ↦ R ω - r0)
    have h2 : ∫ ω, |R ω - r0| ∂μ ≤ ∫ _ω : Ω, osc ∂μ :=
      integral_mono hi_γ.abs (integrable_const _) fun ω ↦ hRo ω
    rw [hc osc] at h2
    exact h1.trans h2
  have hb : 0 ≤ b := (abs_nonneg _).trans bφ
  have bprod : |((∫ ω, q ω ∂μ) - 1) * ((∫ ω, R ω ∂μ) - r0)| ≤ b * osc := by
    rw [abs_mul]
    exact mul_le_mul bφ bγ (abs_nonneg _) hb
  have e : (∫ ω, q ω * R ω ∂μ) - (∫ ω, q ω ∂μ) * (∫ ω, R ω ∂μ) =
      (∫ ω, (q ω - 1) * (R ω - r0) ∂μ) -
        ((∫ ω, q ω ∂μ) - 1) * ((∫ ω, R ω ∂μ) - r0) := by
    rw [sqR]
    ring
  rw [e]
  have h3 := abs_sub (∫ ω, (q ω - 1) * (R ω - r0) ∂μ)
    (((∫ ω, q ω ∂μ) - 1) * ((∫ ω, R ω ∂μ) - r0))
  have e2 : 2 * b * osc = b * osc + b * osc := by ring
  linarith

/-! ## Section 2. The quotient of a set from the range of the kernel, and its product form -/

/-- The quotient of the kernels at two coarse fields is measurable and bounded over the fine
    fields. -/
private lemma kerQuot_facts (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (V V0 : Link4D Nc → G) :
    ∃ Mq : ℝ,
      Measurable (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) ∧
      ∀ U' : Link4D Nf → G, |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0| ≤ Mq := by
  have hc : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).div
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V0)
      fun U' ↦ (stapledBlockKer_pos G hs a U' V0).ne'
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨stapledBlockKer G (Nf := Nf) (Nc := Nc) s a y V /
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a y V0, hc.measurable, fun U' ↦ ?_⟩
  rw [abs_of_nonneg (div_pos (stapledBlockKer_pos G hs a U' V)
    (stapledBlockKer_pos G hs a U' V0)).le]
  exact hy (Set.mem_univ U')

/-- **THE RANGE OF THE QUOTIENT OF A SET FROM THE RANGE OF THE KERNEL.** If at every fine field
    the kernel at `Vp` lies between `exp (-K₁)` and `exp K₁` times the kernel at `V0`, the
    quotient of every set from `V0` to `Vp` lies between `exp (-K₁)` and `exp K₁` at every
    outside. -/
theorem setKernelRatio_range_of_kernel_range (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V0 Vp : Link4D Nc → G) {K₁ : ℝ}
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (U : Link4D Nf → G) :
    Real.exp (-K₁) ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ∧
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ≤ Real.exp K₁ := by
  have h3 : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
        Real.exp (2 * K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2 :=
    fun U' ↦ by
      have h := (hk U').2
      have hp := (stapledBlockKer_pos G (Nf := Nf) (Nc := Nc) hs a U' Vp).le
      have h0 := mul_nonneg (Real.exp_pos K₁).le
        (stapledBlockKer_pos G (Nf := Nf) (Nc := Nc) hs a U' V0).le
      have h2 := mul_le_mul h h hp h0
      have e : Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 *
            (Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) =
          Real.exp (2 * K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2 := by
        rw [two_mul, Real.exp_add]
        ring
      rw [e] at h2
      exact h2
  obtain ⟨h1, h2, -⟩ := setKernelRatio_bounds_of_kernel_bounds G hs a hW hWpos S V0 Vp Vp
    (fun U' ↦ ⟨(hk U').1, (hk U').2, h3 U'⟩) U
  exact ⟨h1, h2⟩

/-- **THE MEAN OF ONE STEP OF A KERNEL QUOTIENT TIMES THE QUOTIENT OF A SET.** For four coarse
    fields with `ker (·, V11) ker (·, V00) = ker (·, V10) ker (·, V01)` and a set `S` whose
    links the quotient `ker (·, V01) / ker (·, V00)` does not read: the mean of one step at
    `V00` of that quotient times the quotient of the set from `V00` to `V10` is
    `Z V11 / Z V00`, `Z = stepStapledWeight G s a W`. -/
theorem weightCondFluctExpect_mul_setKernelRatio (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V00 V10 V01 V11 : Link4D Nc → G)
    (hfac : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V11 *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V10 *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01)
    (hoff : ∀ (U : Link4D Nf → G) (u : Subtype S → G),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U') V00 =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
  have hkpos : ∀ (V : Link4D Nc → G) (U' : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V := fun V U' ↦
    stapledBlockKer_pos G hs a U' V
  obtain ⟨M11, h11_m, h11_b⟩ := kerQuot_facts G (Nf := Nf) hs a V11 V00
  have hq11 : (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V11 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00) =
      fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V10 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00) := funext fun U' ↦ by
    rw [div_mul_div_comm, ← hfac U', mul_div_mul_right _ _ (hkpos V00 U').ne']
  have hinner : (fun U' : Link4D Nf → G ↦
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
          (fun U'' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U'' V11 /
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U'' V00) V00 U') =
      fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U' := funext fun U' ↦ by
    rw [hq11]
    exact stepSetCondExpectW_pull_out_off_set G s a W S _ _ V00 U' (fun u ↦ hoff U' u)
  have ht := stepSetCondExpectW_tower G hs a hW hWpos S (fun _ : Link4D Nf ↦ True)
    (fun _ _ ↦ trivial) h11_m h11_b V00 (fun _ : Link4D Nf ↦ (1 : G))
  rw [hinner] at ht
  rw [← stepSetCondExpectW_true_eq G hs a W _ V00 (fun _ : Link4D Nf ↦ (1 : G)), ht,
    stepSetCondExpectW_true_eq G hs a W _ V00 (fun _ : Link4D Nf ↦ (1 : G)),
    weightCondFluctExpect_kernel_ratio G hs a W V00 V11]

/-! ## Section 3. The mixed difference of the weight of a step from an oscillation -/

/-- **THE MIXED DIFFERENCE FROM AN OSCILLATION, LINEAR FORM.** Under the hypotheses on the four
    coarse fields and the set of `stepStapledWeight_fourPoint_of_set_two_sided`: if the
    quotient of the set from `V00` to `V10` is at least `exp (-K₁)` and its values at any two
    outsides differ by at most `osc`, with `2 osc exp K₁ ≤ 1`, then

        |log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 4 osc exp K₁. -/
theorem abs_log_stepStapledWeight_fourPoint_le_of_oscillation (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V00 V10 V01 V11 : Link4D Nc → G)
    (hfac : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V11 *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V10 *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01)
    (hoff : ∀ (U : Link4D Nf → G) (u : Subtype S → G),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00)
    {K₁ osc : ℝ} (hosc0 : 0 ≤ osc)
    (hRlo : ∀ U : Link4D Nf → G,
      Real.exp (-K₁) ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U)
    (hosc : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U'| ≤ osc)
    (hsmall : 2 * osc * Real.exp K₁ ≤ 1) :
    |Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) +
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00)| ≤
      4 * osc * Real.exp K₁ := by
  obtain ⟨α, -, hr⟩ := exists_range_of_oscillation hosc0 hRlo hosc hsmall
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * osc * Real.exp K₁ := ⟨_, rfl⟩
  have h4 : 4 * osc * Real.exp K₁ = ε + ε := by
    rw [hε]
    ring
  have hlo : ∀ U : Link4D Nf → G, Real.exp (-ε) * (α * Real.exp ε) ≤
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U := fun U ↦ by
    have e : Real.exp (-ε) * (α * Real.exp ε) = α := by
      rw [mul_comm α, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [e]
    exact (hr U).1
  have hhi : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U ≤
        Real.exp ε * (α * Real.exp ε) := fun U ↦ by
    have e : Real.exp ε * (α * Real.exp ε) = Real.exp (4 * osc * Real.exp K₁) * α := by
      rw [h4, Real.exp_add]
      ring
    rw [e]
    exact (hr U).2
  have h := abs_log_stepStapledWeight_fourPoint_le G hs a hW hWpos S V00 V10 V01 V11 hfac
    hoff hlo hhi
  rw [h4]
  linarith

/-- **THE MIXED DIFFERENCE FROM AN OSCILLATION, BILINEAR FORM.** Four coarse fields with
    `ker (·, V11) ker (·, V00) = ker (·, V10) ker (·, V01)` and a set `S` whose links the
    quotient `ker (·, V01) / ker (·, V00)` does not read. If at every fine field the kernel at
    `V10` lies between `exp (-Ku)` and `exp Ku` times the kernel at `V00` and the kernel at
    `V01` between `exp (-Kv)` and `exp Kv` times it, and the values of the quotient of the set
    from `V00` to `V10` at any two outsides differ by at most `osc`, then, with
    `δ = 2 osc (exp Kv - 1) exp (Ku + Kv) ≤ 1/2`:

        |log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 δ. -/
theorem abs_log_stepStapledWeight_fourPoint_le_of_oscillation_and_ranges (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V00 V10 V01 V11 : Link4D Nc → G)
    (hfac : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V11 *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V10 *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01)
    (hoff : ∀ (U : Link4D Nf → G) (u : Subtype S → G),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) V00 =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00)
    {Ku Kv osc : ℝ} (hosc0 : 0 ≤ osc)
    (hku : ∀ U' : Link4D Nf → G,
      Real.exp (-Ku) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V10 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V10 ≤
          Real.exp Ku * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00)
    (hkv : ∀ U' : Link4D Nf → G,
      Real.exp (-Kv) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 ≤
          Real.exp Kv * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00)
    (hosc : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U'| ≤ osc)
    (hδ : 2 * osc * (Real.exp Kv - 1) * Real.exp (Ku + Kv) ≤ 1 / 2) :
    |Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) +
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00)| ≤
      2 * (2 * osc * (Real.exp Kv - 1) * Real.exp (Ku + Kv)) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V00
  have hkpos : ∀ (V : Link4D Nc → G) (U' : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V := fun V U' ↦
    stapledBlockKer_pos G hs a U' V
  have hZ00 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V00
  have hZ10 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V10
  have hZ01 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V01
  have hZ11 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V11
  -- the quotient of the kernels at `V01` and `V00`
  have hqv_lo : ∀ U' : Link4D Nf → G, Real.exp (-Kv) ≤
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 := fun U' ↦
    (le_div_iff₀ (hkpos V00 U')).mpr (hkv U').1
  have hqv_hi : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 ≤ Real.exp Kv := fun U' ↦
    (div_le_iff₀ (hkpos V00 U')).mpr (hkv U').2
  have hqv_abs : ∀ U' : Link4D Nf → G,
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 - 1| ≤ Real.exp Kv - 1 := fun U' ↦ by
    have h1 := hqv_lo U'
    have h2 := hqv_hi U'
    have h3 := Real.add_one_le_exp (-Kv)
    have h4 := Real.add_one_le_exp Kv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb0 : 0 ≤ Real.exp Kv - 1 := (abs_nonneg _).trans (hqv_abs (fun _ ↦ 1))
  -- the quotient of the set
  have hR_m := measurable_setKernelRatio G hs a hW S V00 V10
  obtain ⟨MR, hMR⟩ := exists_abs_setKernelRatio_le G hs a hW hWpos S V00 V10
  have hRlo : ∀ U : Link4D Nf → G, Real.exp (-Ku) ≤
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U := fun U ↦
    (setKernelRatio_range_of_kernel_range G hs a hW hWpos S V00 V10 hku U).1
  obtain ⟨Mv, hv_m, hv_b⟩ := kerQuot_facts G (Nf := Nf) hs a V01 V00
  -- integrability under the law of the step
  have hi_v : Integrable (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00)
      (stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) :=
    integrable_stepLaw_of_bounded G hs a hW hWpos V00 hv_m hv_b
  have hi_R : Integrable (fun U : Link4D Nf → G ↦
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U)
      (stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) :=
    integrable_stepLaw_of_bounded G hs a hW hWpos V00 hR_m hMR
  have hvR_m : Measurable (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U) := hv_m.mul hR_m
  have hvR_b : ∀ U : Link4D Nf → G,
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U| ≤ Mv * MR := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hv_b U) (hMR U) (abs_nonneg _) ((abs_nonneg _).trans (hv_b U))
  have hi_vR : Integrable (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U)
      (stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) :=
    integrable_stepLaw_of_bounded G hs a hW hWpos V00 hvR_m hvR_b
  -- the three integrals
  have hA : ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    rw [integral_stepLaw G hs a hW hWpos V00
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U)]
    exact weightCondFluctExpect_mul_setKernelRatio G hs a hW hWpos S V00 V10 V01 V11 hfac hoff
  have hB : ∫ U, setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 :=
    integral_stepLaw_setKernelRatio G hs a hW hWpos S V00 V10
  have hC : ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    rw [integral_stepLaw G hs a hW hWpos V00
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00)]
    exact weightCondFluctExpect_kernel_ratio G hs a W V00 V01
  -- the covariance
  have hcov := abs_integral_mul_sub_integral_mul_integral_le
    (stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) hi_v hi_R hi_vR
    (r0 := setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 (fun _ ↦ 1))
    hqv_abs (fun U ↦ hosc U (fun _ ↦ 1))
  rw [hA, hB, hC] at hcov
  -- the lower bounds of the two means
  have hBlo : Real.exp (-Ku) ≤ stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    rw [← hB]
    have h := integral_mono (integrable_const (Real.exp (-Ku))) hi_R hRlo
    have hc : ∫ _U : Link4D Nf → G, Real.exp (-Ku)
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) = Real.exp (-Ku) := by simp
    rw [hc] at h
    exact h
  have hClo : Real.exp (-Kv) ≤ stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01 /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    rw [← hC]
    have h := integral_mono (integrable_const (Real.exp (-Kv))) hi_v hqv_lo
    have hc : ∫ _U : Link4D Nf → G, Real.exp (-Kv)
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V00) = Real.exp (-Kv) := by simp
    rw [hc] at h
    exact h
  -- the three quotients of the weights
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01 /
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := ⟨_, rfl⟩
  rw [← hAd, ← hBd, ← hCd] at hcov
  rw [← hBd] at hBlo
  rw [← hCd] at hClo
  have hA0 : 0 < A := by
    rw [hAd]
    exact div_pos hZ11 hZ00
  have hB0 : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hC0 : 0 < C := lt_of_lt_of_le (Real.exp_pos _) hClo
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = 2 * osc * (Real.exp Kv - 1) * Real.exp (Ku + Kv) := ⟨_, rfl⟩
  rw [← hδd] at hδ ⊢
  have hδ0 : 0 ≤ δ := by
    rw [hδd]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hosc0) hb0) (Real.exp_pos _).le
  -- `2 b osc ≤ δ C B`
  have hCB : Real.exp (-(Ku + Kv)) ≤ C * B := by
    have h := mul_le_mul hClo hBlo (Real.exp_pos _).le hC0.le
    have e : Real.exp (-Kv) * Real.exp (-Ku) = Real.exp (-(Ku + Kv)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e] at h
    exact h
  have hd : 2 * (Real.exp Kv - 1) * osc ≤ δ * (C * B) := by
    have h := mul_le_mul_of_nonneg_left hCB hδ0
    have e : δ * Real.exp (-(Ku + Kv)) = 2 * (Real.exp Kv - 1) * osc := by
      rw [hδd, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      ring
    rw [e] at h
    exact h
  have hlog := abs_log_sub_log_sub_log_le_of_abs_sub_mul_le hA0 hB0 hC0 hδ0 hδ
    (hcov.trans hd)
  rw [hAd, hBd, hCd, Real.log_div hZ11.ne' hZ00.ne', Real.log_div hZ10.ne' hZ00.ne',
    Real.log_div hZ01.ne' hZ00.ne'] at hlog
  have e : Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) +
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00) =
      Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00) -
        (Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00)) -
        (Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00)) := by ring
  rw [e]
  exact hlog

end

end Aperanton.MixedDifferenceOfTheWeightOfAStepFromAnOscillationOfAMeanOverASetOfLinks4D
