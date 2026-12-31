/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.OneRungNestedSetsClassTower4D
import Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
import Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
import Aperanton.ProductOfTwoMeansWithARangeOnAGoodSetAndAWiderRangeOffIt4D
import Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D
/-!
# The tower of the mean over a set of links at any fine weight, and the passage to the whole
weight of a step

Namespace
`Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stepSetCondExpectW`, `stepSetCondExpectW_eq_div`, `stepSetCondExpectW_wilson` of root 2591
(the mean over the links of a set at a general fine weight); `stepSetCondExpect` of root 894;
`stepSetIntegral`, `stepSetPartition`, `stepSetPartition_pos` of root 902; the rules and the
tower of the mean over a set at Wilson's weight and `nested_of_step` of root 914; the structure
`ClassCondExpectTower` of root 912; `stepSetCondExpect_pull_out_off_set` of root 922;
`stepSetIntegral_true_eq` of root 1054; `stepStapledWeight`, `stepStapledWeight_pos` of root
491; `weightCondFluctExpect` of root 845; `stapledBlockKer`, `stapledBlockKer_pos`,
`continuous_stapledBlockKer_left` of root 469; `linkHaar4D`, `wilsonBoltzmann4D` of the lattice
model; `neg_log_add_neg_log_ge_of_two_ranges` of root 2381 and
`neg_log_add_neg_log_ge_of_mul_le_of_range` of root 2360 (the product of two means under a
probability measure).

## What it proves

Throughout `W` is a function of the fine field, `S` a set of fine links, `ker (U, V)` the
kernel `stapledBlockKer` of one block step, `Z V = stepStapledWeight G s a W V` the weight of
the step, and `E_S` the mean `stepSetCondExpectW … S` over the links of `S`.

1. THE RULES OF THE MEAN OVER A SET AT A GENERAL FINE WEIGHT. `stepSetCondExpectW_patchLinks_self`
   (the mean does not read the links of the set); `stepSetCondExpectW_pull_out_off_set` (a
   factor that does not read the links of the set comes out); and for a continuous positive
   `W`: `stepSetCondExpect_zero_weight_pos`, `stepSetCondExpectW_nonneg`,
   `stepSetCondExpectW_mono`, `stepSetCondExpectW_const`, `stepSetCondExpectW_const_mul`,
   `stepSetCondExpectW_add`, `abs_stepSetCondExpectW_le`, `measurable_stepSetCondExpectW`.
2. THE TOWER. `stepSetCondExpectW_tower`: for `S_a ⊆ S`, a continuous positive `W` and a
   bounded measurable `f`, `E_S (E_{S_a} f) = E_S f`. `stepSetClassTowerW`: the means over an
   increasing family of sets as a `ClassCondExpectTower` on the bounded measurable functions,
   with `stepSetClassTowerW_E`, `stepSetClassTowerW_globalE`, `stepSetClassTowerW_adm`.
   `stepSetCondExpectW_true_eq`: over all the links the mean is `weightCondFluctExpect`.
3. THE QUOTIENT OF A SET. `stepSetCondExpectW_kernel_ratio`, `stepSetIntegral_zero_wilson_eq`,
   `stepSetCondExpect_kernel_ratio`: at the coarse field `V` the mean over `S` of
   `ker (·, V') / ker (·, V)` is the quotient of the integrals of `W` over the links of `S`
   under the two kernels; at Wilson's weight, of the partition integrals of the set.
   `setKernelRatio G s a W S V V' U` names it as a function of the fine field;
   `setKernelRatio_eq`, `measurable_setKernelRatio`, `setKernelRatio_nonneg`,
   `exists_abs_setKernelRatio_le`. `setKernelRatio_bounds_of_kernel_bounds`: if at every fine
   field `exp (-K₁) ker (·, V0) ≤ ker (·, Vp) ≤ exp K₁ ker (·, V0)` and
   `ker (·, Vp) ker (·, Vm) ≤ exp (2 K) ker (·, V0)²`, then at EVERY outside the quotient of
   the set at `Vp` lies in `[exp (-K₁), exp K₁]` and the product of the quotients of the set at
   `Vp` and `Vm` is at most `exp (2 K) cosh K₁ ^ 2`.
4. THE LAW OF A STEP. `stepLaw G s a W V0`, the Haar measure of the fine links with the density
   `ker (·, V0) W` over its integral; `stepLaw_isProbabilityMeasure`; `integral_stepLaw` (the
   integral under it is `weightCondFluctExpect G s a W f V0`); `integrable_stepLaw_of_bounded`;
   `integral_stepLaw_setKernelRatio` (the integral of the quotient of ANY set from `V0` to `V`
   is `Z V / Z V0`).
5. THE PASSAGE, for the second difference `-log Z Vp - log Z Vm + 2 log Z V0`.
   `neg_log_stepStapledWeight_secondDifference_ge_of_set_means`: with a bounded measurable `χ`
   of mean at most `p` under one step at `V0`; at every fine field either `χ = 0`, the quotient
   of the set at `Vp` in `[α, exp w α]` and the product of the two quotients at most
   `exp (-2 sd)`, or `χ ≥ 1`, the quotient in `[exp (-k) α, exp (w + k) α]` and the product at
   most `exp (2 K)`: the second difference is at least
   `2 sd - w² / 4 - 2 p (exp (K + sd) cosh (K + sd + w / 2 + k) - 1)`.
   `neg_log_stepStapledWeight_secondDifference_ge_of_set_range`: with `χ ≥ 0`, the quotient of
   the set at `Vp` in `[α, exp w α]` at every fine field and the product at most
   `exp (-2 sd) + (exp (2 K) - exp (-2 sd)) χ`: the second difference is at least
   `2 sd - w² / 4 - p exp (w / 2) (exp (2 (K + sd)) - 1)`.
   `exists_range_of_oscillation`: a function with values at least `exp (-K₁)` and an
   oscillation at most `osc`, `2 osc exp K₁ ≤ 1`, has its values in `[α, exp (4 osc exp K₁) α]`.
6. THE MIXED PASSAGE, at four coarse fields. `stapledBlockKer_mul_eq_of_exchange`: if at every
   coarse link the pair of values of `V11`, `V00` is the pair of `V10`, `V01` in one of the
   two orders, `ker (·, V11) ker (·, V00) = ker (·, V10) ker (·, V01)`.
   `weightCondFluctExpect_kernel_ratio`: the mean of one step at `V0` of
   `ker (·, V) / ker (·, V0)` is `Z V / Z V0`.
   `stepStapledWeight_fourPoint_of_set_two_sided`: if that product identity holds, the quotient
   `ker (·, V01) / ker (·, V00)` does not read the links of `S`, and at every outside the
   quotient of the set from `V00` to `V10` lies in `[exp (-ε) m, exp ε m]`, then
   `exp (-2 ε) Z V10 Z V01 ≤ Z V11 Z V00 ≤ exp (2 ε) Z V10 Z V01`;
   `abs_log_stepStapledWeight_fourPoint_le`:
   `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 ε`.

## The row

Root 2392 holds the second difference of the free energy of a region at ONE outside, from the
midpoint law of the box integral with the share of the chart complement; roots 2360 and 2381
hold the product of two means from a pointwise bound of the product and a range of one
factor, under any probability measure; root 914 holds the tower of the means over nested sets
at Wilson's weight, and root 1696 builds on it the pin over selected annuli. What the plan
page of the wall records as not written (section 24.48, item 4) is the passage from the
regional statements to the weight of a step with ALL its fine links integrated: the weight of
the next level is `stepStapledWeight G s a W` with `W` the weight of the level, and the chart
potential `stepChartPot` of the next step (root 2591) reads its logarithm. Statements 5 and 6
are that passage at every continuous positive fine weight. The quotient of the weights of the
step at two coarse fields is the mean, under one step, of the quotient of the set (the tower
with `S` inside the set of all links), so a product bound of two quotients of the set at the
outsides passes to the second difference (statement 5, through roots 2381 and 2360 read under
the law of the step), and a two-sided ratio of ONE quotient of the set over the outsides
passes to the mixed difference at four coarse fields (statement 6, by the tower, the pull-out
and monotonicity). The hypotheses are what regional statements conclude: the product of the
two quotients at one outside is the exponential of minus the second difference of the free
energy of the set there; `w` is the range of the quotient over the outsides (the pin); `p` is
the weight of the outsides that are not good; `ε` is the exponent of the two-sided ratio of a
mean over a set at two outsides.

## The constants at the values the hypotheses force

At `p = 0` and `w = 0` the bound of statement 5 is `2 sd`, the second difference at one
outside. The loss `w² / 4` is of the second order in the range: with the oscillation
`2 B (1/2)^J` of a pin across `J` annuli for a quotient within `B` of one, `w` is about
`4 B (1/2)^J` and the loss `4 B² (1/4)^J`. With `x = K + sd` the term of the second form is
`p exp (w / 2) (exp (2 x) - 1)`, about `2 p x`. In statement 3 the product bound at an
outside that is not good is `exp (2 K) cosh K₁ ^ 2 ≤ exp (2 K + K₁²)`: of the second order in
the displacement of the coarse field when `K` is of the second and `K₁` of the first order.
In statement 6 the exponent doubles: a two-sided ratio `exp (± ε)` of the mean over the set
gives `2 ε` for the four weights.

## The controls

`S` empty in statement 5: the quotient of the set is `ker (U, V') / ker (U, V)` at the fine
field itself, and the statement is root 2381 for the two kernel quotients under the law of the
step. `S` the set of all links: the quotient of the set is the constant `Z V' / Z V`, `w = 0`
and `p = 0` are admitted and the statement is an equality when `exp (-2 sd)` is the product.
`Vp = Vm = V0`: both quotients are one, `α = 1`, `sd = 0`, and the statement reads `0 ≤ 0`.
Statement 6 with `V10 = V00` and `V11 = V01`: the quotient of the set is one, `m = 1`, `ε = 0`
are admitted and the statement reads `Z V01 Z V00 ≤ Z V01 Z V00` twice. Statement 3 with
`Vp = Vm = V0`, `K₁ = 0`, `K = 0`: the bounds read `1 ≤ 1 ≤ 1` and `1 ≤ 1`.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): the midpoint
inequality of `stepChartPot` of root 2591 at `W = towerLevelWeight … r (k + 1)`, whose
logarithm is the logarithm of `stepStapledWeight` at the weight of the level above; and the
three properties of that chart potential on the shells of an annulus that roots 2536 and 2586
take as hypotheses. For the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374). The class tower
of statement 2 is what the pin over selected annuli (root 1696) reads at a general fine
weight.

## The names it supplies

`stepSetCondExpectW_patchLinks_self`; `stepSetCondExpectW_pull_out_off_set`;
`stepSetCondExpect_zero_weight_pos`; `stepSetCondExpectW_nonneg`; `stepSetCondExpectW_mono`;
`stepSetCondExpectW_const`; `stepSetCondExpectW_const_mul`; `stepSetCondExpectW_add`;
`abs_stepSetCondExpectW_le`; `measurable_stepSetCondExpectW`; `stepSetCondExpectW_tower`;
`stepSetClassTowerW`; `stepSetClassTowerW_E`; `stepSetClassTowerW_globalE`;
`stepSetClassTowerW_adm`; `stepSetCondExpectW_true_eq`; `stepSetCondExpectW_kernel_ratio`;
`stepSetIntegral_zero_wilson_eq`; `stepSetCondExpect_kernel_ratio`; `setKernelRatio`;
`setKernelRatio_eq`; `measurable_setKernelRatio`; `setKernelRatio_nonneg`;
`exists_abs_setKernelRatio_le`; `setKernelRatio_bounds_of_kernel_bounds`; `stepLaw`;
`stepLaw_isProbabilityMeasure`; `integral_stepLaw`; `integrable_stepLaw_of_bounded`;
`integral_stepLaw_setKernelRatio`;
`neg_log_stepStapledWeight_secondDifference_ge_of_set_means`;
`neg_log_stepStapledWeight_secondDifference_ge_of_set_range`; `exists_range_of_oscillation`;
`stapledBlockKer_mul_eq_of_exchange`; `weightCondFluctExpect_kernel_ratio`;
`stepStapledWeight_fourPoint_of_set_two_sided`; `abs_log_stepStapledWeight_fourPoint_le`.

## The domain of the statements

Every compact second countable Hausdorff group with its Haar probability, every continuous
plaquette function, every sharpness, every pair of lattices, every decidable set of fine
links, every coarse field. The rules that divide by the mean of the weight, the tower, the
law of a step and the passages: continuous positive fine weights and bounded measurable
functions. `stepSetCondExpectW_patchLinks_self`, `stepSetCondExpectW_pull_out_off_set`,
`stepSetCondExpectW_const_mul`, `stepSetCondExpectW_true_eq`, the kernel-ratio identities and
`stapledBlockKer_mul_eq_of_exchange`: every fine weight.
-/

set_option autoImplicit false

namespace Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D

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

open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect patchLinks)
open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral stepSetPartition_pos
  stepSetCondExpect_eq_div)
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D (ClassCondExpectTower)
open Aperanton.OneRungNestedSetsClassTower4D (stepSetCondExpect_patchLinks_self
  stepSetCondExpect_const stepSetCondExpect_const_mul stepSetCondExpect_mono
  stepSetCondExpect_add measurable_stepSetCondExpect stepSetCondExpect_tower nested_of_step)
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
  (stepSetCondExpect_pull_out_off_set)
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
  (stepSetIntegral_true_eq)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div stepSetCondExpectW_wilson)
open Aperanton.ProductOfTwoMeansWithARangeOnAGoodSetAndAWiderRangeOffIt4D
  (neg_log_add_neg_log_ge_of_two_ranges)
open Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D
  (neg_log_add_neg_log_ge_of_mul_le_of_range)

/-! ## Section 1. The mean over a set of links at any fine weight: its rules and its tower -/

/-- A continuous positive function of the fine field lies between two positive numbers. -/
private lemma exists_pos_bounds {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {N : Fin 4 → ℕ} {W : (Link4D N → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U) :
    ∃ m M : ℝ, 0 < m ∧ ∀ U, m ≤ W U ∧ W U ≤ M := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hW.continuousOn
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hW.continuousOn
  exact ⟨W x, W y, hWpos x, fun U ↦ ⟨hx (Set.mem_univ U), hy (Set.mem_univ U)⟩⟩

/-- The mean over a set at a general fine weight does not read the links of the set. -/
theorem stepSetCondExpectW_patchLinks_self (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (f : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (u : Subtype S → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc (patchLinks S u U) =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U := by
  unfold stepSetCondExpectW
  rw [stepSetCondExpect_patchLinks_self G s a 0 S (fun U' ↦ W U' * f U') Vc u U,
    stepSetCondExpect_patchLinks_self G s a 0 S W Vc u U]

/-- **THE PULL-OUT AT A GENERAL FINE WEIGHT.** A factor that does not read the links of the set
    comes out of the mean over the set. -/
theorem stepSetCondExpectW_pull_out_off_set (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (f g : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hg : ∀ u : Subtype S → G, g (patchLinks S u U) = g U) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (fun U' ↦ f U' * g U') Vc U =
      g U * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U := by
  have h : (fun U' : Link4D Nf → G ↦ W U' * (f U' * g U')) =
      fun U' ↦ W U' * f U' * g U' := funext fun U' ↦ by ring
  unfold stepSetCondExpectW
  rw [h, stepSetCondExpect_pull_out_off_set G s a 0 S (fun U' ↦ W U' * f U') g Vc U hg,
    mul_div_assoc]

/-- The mean over a set at the coupling zero of a continuous positive weight is positive. -/
theorem stepSetCondExpect_zero_weight_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U := by
  obtain ⟨m, M, hm, hWb⟩ := exists_pos_bounds hW hWpos
  have hWabs : ∀ U' : Link4D Nf → G, |W U'| ≤ M := fun U' ↦
    abs_le.mpr ⟨by linarith [(hWb U').1, (hWb U').2], (hWb U').2⟩
  have hc : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ m) U'| ≤ |m| := fun _ ↦ le_rfl
  have h := stepSetCondExpect_mono G hs a 0 S measurable_const hW.measurable hc hWabs
    (fun U' ↦ (hWb U').1) Vc U
  rw [stepSetCondExpect_const G hs a 0 S m Vc U] at h
  exact lt_of_lt_of_le hm h

/-- The mean over a set at a general fine weight of a nonnegative bounded measurable function is
    nonnegative. -/
theorem stepSetCondExpectW_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (hf0 : ∀ U, 0 ≤ f U) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U := by
  obtain ⟨m, M, hm, hWb⟩ := exists_pos_bounds hW hWpos
  have hWabs : ∀ U' : Link4D Nf → G, |W U'| ≤ M := fun U' ↦
    abs_le.mpr ⟨by linarith [(hWb U').1, (hWb U').2], (hWb U').2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hWabs U)
  have hWf_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * f U') := hW.measurable.mul hf_m
  have hWf_b : ∀ U' : Link4D Nf → G, |W U' * f U'| ≤ M * B := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hf_b U') (abs_nonneg _) hM0
  have hc : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ (0 : ℝ)) U'| ≤ 0 :=
    fun _ ↦ le_of_eq abs_zero
  have h : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun _ ↦ (0 : ℝ)) Vc U ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') Vc U :=
    stepSetCondExpect_mono G hs a 0 S measurable_const hWf_m hc hWf_b
      (fun U' ↦ mul_nonneg (hWpos U').le (hf0 U')) Vc U
  rw [stepSetCondExpect_const G hs a 0 S 0 Vc U] at h
  unfold stepSetCondExpectW
  exact div_nonneg h (stepSetCondExpect_zero_weight_pos G hs a hW hWpos S Vc U).le

/-- The mean over a set at a general fine weight is monotone on the bounded measurable
    functions. -/
theorem stepSetCondExpectW_mono (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {f g : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    {Bf Bg : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (hle : ∀ U, f U ≤ g U) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U ≤
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S g Vc U := by
  obtain ⟨m, M, hm, hWb⟩ := exists_pos_bounds hW hWpos
  have hWabs : ∀ U' : Link4D Nf → G, |W U'| ≤ M := fun U' ↦
    abs_le.mpr ⟨by linarith [(hWb U').1, (hWb U').2], (hWb U').2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hWabs U)
  have hWf_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * f U') := hW.measurable.mul hf_m
  have hWg_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * g U') := hW.measurable.mul hg_m
  have hWf_b : ∀ U' : Link4D Nf → G, |W U' * f U'| ≤ M * Bf := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hf_b U') (abs_nonneg _) hM0
  have hWg_b : ∀ U' : Link4D Nf → G, |W U' * g U'| ≤ M * Bg := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hg_b U') (abs_nonneg _) hM0
  have h : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') Vc U ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * g U') Vc U :=
    stepSetCondExpect_mono G hs a 0 S hWf_m hWg_m hWf_b hWg_b
      (fun U' ↦ mul_le_mul_of_nonneg_left (hle U') (hWpos U').le) Vc U
  unfold stepSetCondExpectW
  exact div_le_div_of_nonneg_right h (stepSetCondExpect_zero_weight_pos G hs a hW hWpos S Vc U).le

/-- The mean over a set at a general fine weight of a constant is the constant. -/
theorem stepSetCondExpectW_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (c : ℝ) (Vc : Link4D Nc → G)
    (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (fun _ ↦ c) Vc U = c := by
  have hpos := stepSetCondExpect_zero_weight_pos G hs a hW hWpos S Vc U
  have h : (fun U' : Link4D Nf → G ↦ W U' * c) = fun U' ↦ c * W U' :=
    funext fun U' ↦ mul_comm _ _
  unfold stepSetCondExpectW
  rw [h, stepSetCondExpect_const_mul G s a 0 S c W Vc U, mul_div_assoc, div_self hpos.ne',
    mul_one]

/-- The mean over a set at a general fine weight of a constant multiple. -/
theorem stepSetCondExpectW_const_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (c : ℝ) (f : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (fun U' ↦ c * f U') Vc U =
      c * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U := by
  have h : (fun U' : Link4D Nf → G ↦ W U' * (c * f U')) = fun U' ↦ c * (W U' * f U') :=
    funext fun U' ↦ mul_left_comm _ _ _
  unfold stepSetCondExpectW
  rw [h, stepSetCondExpect_const_mul G s a 0 S c (fun U' ↦ W U' * f U') Vc U, mul_div_assoc]

/-- The mean over a set at a general fine weight of a sum of two bounded measurable
    functions. -/
theorem stepSetCondExpectW_add (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {f g : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    {Bf Bg : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (fun U' ↦ f U' + g U') Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U +
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S g Vc U := by
  obtain ⟨m, M, hm, hWb⟩ := exists_pos_bounds hW hWpos
  have hWabs : ∀ U' : Link4D Nf → G, |W U'| ≤ M := fun U' ↦
    abs_le.mpr ⟨by linarith [(hWb U').1, (hWb U').2], (hWb U').2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hWabs U)
  have hWf_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * f U') := hW.measurable.mul hf_m
  have hWg_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * g U') := hW.measurable.mul hg_m
  have hWf_b : ∀ U' : Link4D Nf → G, |W U' * f U'| ≤ M * Bf := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hf_b U') (abs_nonneg _) hM0
  have hWg_b : ∀ U' : Link4D Nf → G, |W U' * g U'| ≤ M * Bg := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hg_b U') (abs_nonneg _) hM0
  have h : (fun U' : Link4D Nf → G ↦ W U' * (f U' + g U')) =
      fun U' ↦ W U' * f U' + W U' * g U' := funext fun U' ↦ mul_add _ _ _
  have hadd : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S
        (fun U' ↦ W U' * f U' + W U' * g U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') Vc U +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * g U') Vc U :=
    stepSetCondExpect_add G hs a 0 S hWf_m hWg_m hWf_b hWg_b Vc U
  unfold stepSetCondExpectW
  rw [h, hadd, add_div]

/-- The mean over a set at a general fine weight of a function bounded by `B` is bounded by
    `B`. -/
theorem abs_stepSetCondExpectW_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    |stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hf_b U)
  have hcB : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ B) U'| ≤ B := fun _ ↦
    le_of_eq (abs_of_nonneg hB0)
  have hcnB : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ -B) U'| ≤ B := fun _ ↦ by
    change |(-B)| ≤ B
    rw [abs_neg, abs_of_nonneg hB0]
  have hup := stepSetCondExpectW_mono G hs a hW hWpos S hf_m measurable_const hf_b hcB
    (fun U' ↦ (le_abs_self _).trans (hf_b U')) Vc U
  have hlo := stepSetCondExpectW_mono G hs a hW hWpos S measurable_const hf_m hcnB hf_b
    (fun U' ↦ (abs_le.mp (hf_b U')).1) Vc U
  rw [stepSetCondExpectW_const G hs a hW hWpos S B Vc U] at hup
  rw [stepSetCondExpectW_const G hs a hW hWpos S (-B) Vc U] at hlo
  exact abs_le.mpr ⟨hlo, hup⟩

/-- The mean over a set at a general fine weight of a measurable function is measurable in the
    fine field. -/
theorem measurable_stepSetCondExpectW (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) (Vc : Link4D Nc → G) :
    Measurable (fun U : Link4D Nf → G ↦
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U) := by
  have hWf_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * f U') := hW.measurable.mul hf_m
  exact (measurable_stepSetCondExpect G hs a 0 S hWf_m Vc).div
    (measurable_stepSetCondExpect G hs a 0 S hW.measurable Vc)

/-- The tower rule with the inner mean given as a function. -/
private lemma tower_aux (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) (g : (Link4D Nf → G) → ℝ)
    (hg : ∀ U', g U' = stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S_a f Vc U')
    (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S g Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U := by
  obtain ⟨m, M, hm, hWb⟩ := exists_pos_bounds hW hWpos
  have hWm : Measurable W := hW.measurable
  have hWabs : ∀ U' : Link4D Nf → G, |W U'| ≤ M := fun U' ↦
    abs_le.mpr ⟨by linarith [(hWb U').1, (hWb U').2], (hWb U').2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hWabs U)
  have hWf_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * f U') := hWm.mul hf_m
  have hWf_b : ∀ U' : Link4D Nf → G, |W U' * f U'| ≤ M * B := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hf_b U') (abs_nonneg _) hM0
  have hgfun : g = fun U' ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S_a f Vc U' :=
    funext hg
  have hg_m : Measurable g := by
    rw [hgfun]
    exact measurable_stepSetCondExpectW G hs a hW S_a hf_m Vc
  have hg_b : ∀ U' : Link4D Nf → G, |g U'| ≤ B := fun U' ↦ by
    rw [hg U']
    exact abs_stepSetCondExpectW_le G hs a hW hWpos S_a hf_m hf_b Vc U'
  have hWg_m : Measurable (fun U' : Link4D Nf → G ↦ W U' * g U') := hWm.mul hg_m
  have hWg_b : ∀ U' : Link4D Nf → G, |W U' * g U'| ≤ M * B := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hWabs U') (hg_b U') (abs_nonneg _) hM0
  have hindep : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      g (patchLinks S_a u U') = g U' := fun U' u ↦ by
    rw [hg (patchLinks S_a u U'), hg U']
    exact stepSetCondExpectW_patchLinks_self G s a W S_a f Vc u U'
  have hinner : (fun U' : Link4D Nf → G ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S_a (fun U'' ↦ W U'' * g U'') Vc U') =
      fun U' ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S_a (fun U'' ↦ W U'' * f U'') Vc U' := by
    funext U'
    have hpos := stepSetCondExpect_zero_weight_pos G hs a hW hWpos S_a Vc U'
    rw [stepSetCondExpect_pull_out_off_set G s a 0 S_a W g Vc U' (hindep U'), hg U']
    unfold stepSetCondExpectW
    rw [div_mul_cancel₀ _ hpos.ne']
  have hnum : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * g U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') Vc U := by
    rw [← stepSetCondExpect_tower G hs a 0 S_a S hsub hWg_m hWg_b Vc U, hinner,
      stepSetCondExpect_tower G hs a 0 S_a S hsub hWf_m hWf_b Vc U]
  unfold stepSetCondExpectW
  rw [hnum]

/-- **THE TOWER RULE AT A GENERAL FINE WEIGHT.** For `S_a ⊆ S`, a continuous positive fine weight
    and a bounded measurable `f`: the mean over `S` of the mean over `S_a` is the mean over
    `S`. -/
theorem stepSetCondExpectW_tower (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
        (fun U' ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S_a f Vc U') Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U :=
  tower_aux G hs a hW hWpos S_a S hsub hf_m hf_b Vc _ (fun _ ↦ rfl) U

/-- **THE CLASS TOWER AT A GENERAL FINE WEIGHT.** The means over an increasing family of sets of
    fine links at a continuous positive fine weight, at a fixed coarse field, as a tower on the
    bounded measurable functions (the structure of root 912; root 914 holds it for Wilson's
    weight). -/
def stepSetClassTowerW (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) : ClassCondExpectTower (Link4D Nf → G) where
  Adm := fun f ↦ Measurable f ∧ ∃ B : ℝ, ∀ U, |f U| ≤ B
  E := fun m f U ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (S m) f Vc U
  globalE := fun f ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S_top f Vc U_ref
  adm_const := fun c ↦ ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩
  adm_add := fun {f g} hf hg ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact ⟨hf.1.add hg.1, Bf + Bg,
      fun U ↦ (abs_add_le _ _).trans (add_le_add (hBf U) (hBg U))⟩
  adm_mul := fun {f g} hf hg ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    refine ⟨hf.1.mul hg.1, |Bf| * |Bg|, fun U ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hBf U).trans (le_abs_self Bf)) ((hBg U).trans (le_abs_self Bg))
      (abs_nonneg _) (abs_nonneg _)
  adm_E := fun m {f} hf ↦ by
    obtain ⟨B, hB⟩ := hf.2
    exact ⟨measurable_stepSetCondExpectW G hs a hW (S m) hf.1 Vc, B,
      fun U ↦ abs_stepSetCondExpectW_le G hs a hW hWpos (S m) hf.1 hB Vc U⟩
  E_const := fun m c U ↦ stepSetCondExpectW_const G hs a hW hWpos (S m) c Vc U
  globalE_const := fun c ↦ stepSetCondExpectW_const G hs a hW hWpos S_top c Vc U_ref
  E_add := fun m {f g} hf hg U ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpectW_add G hs a hW hWpos (S m) hf.1 hg.1 hBf hBg Vc U
  globalE_add := fun {f g} hf hg ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpectW_add G hs a hW hWpos S_top hf.1 hg.1 hBf hBg Vc U_ref
  E_smul := fun m c {f} _ U ↦ stepSetCondExpectW_const_mul G s a W (S m) c f Vc U
  globalE_smul := fun c {f} _ ↦ stepSetCondExpectW_const_mul G s a W S_top c f Vc U_ref
  E_mono := fun m {f g} hf hg hle U ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpectW_mono G hs a hW hWpos (S m) hf.1 hg.1 hBf hBg hle Vc U
  globalE_mono := fun {f g} hf hg hle ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpectW_mono G hs a hW hWpos S_top hf.1 hg.1 hBf hBg hle Vc U_ref
  E_tower := fun {m M} hmM {f} hf U ↦ by
    obtain ⟨B, hB⟩ := hf.2
    exact stepSetCondExpectW_tower G hs a hW hWpos (S m) (S M)
      (fun e he ↦ nested_of_step S hmono hmM e he) hf.1 hB Vc U
  globalE_tower := fun m {f} hf ↦ by
    obtain ⟨B, hB⟩ := hf.2
    exact stepSetCondExpectW_tower G hs a hW hWpos (S m) S_top (htop m) hf.1 hB Vc U_ref

/-- The conditional means of the class tower at a general fine weight. -/
theorem stepSetClassTowerW_E (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) (m : ℕ) (f : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G) :
    (stepSetClassTowerW G hs a hW hWpos Vc S hmono S_top htop U_ref).E m f U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (S m) f Vc U :=
  rfl

/-- The mean of the class tower at a general fine weight. -/
theorem stepSetClassTowerW_globalE (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) (f : (Link4D Nf → G) → ℝ) :
    (stepSetClassTowerW G hs a hW hWpos Vc S hmono S_top htop U_ref).globalE f =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S_top f Vc U_ref :=
  rfl

/-- The admissible functions of the class tower at a general fine weight are the bounded
    measurable functions. -/
theorem stepSetClassTowerW_adm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) (f : (Link4D Nf → G) → ℝ) :
    (stepSetClassTowerW G hs a hW hWpos Vc S hmono S_top htop U_ref).Adm f ↔
      (Measurable f ∧ ∃ B : ℝ, ∀ U, |f U| ≤ B) :=
  Iff.rfl

/-- **OVER ALL THE LINKS THE MEAN IS THE MEAN OF ONE STEP AT THE WEIGHT** (`weightCondFluctExpect`
    of root 845). -/
theorem stepSetCondExpectW_true_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W F : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (fun _ : Link4D Nf ↦ True) F Vc U =
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W F Vc := by
  have h0 : ∀ U' : Link4D Nf → G, wilsonBoltzmann4D s 0 U' = 1 := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [zero_mul, Real.exp_zero]
  rw [stepSetCondExpectW_eq_div G hs, stepSetIntegral_true_eq, stepSetIntegral_true_eq]
  unfold weightCondFluctExpect stepStapledWeight
  simp only [h0, mul_one]

/-- **THE MEAN OF THE QUOTIENT OF TWO KERNELS IS THE QUOTIENT OF TWO INTEGRALS OVER THE SET.** At
    the coarse field `V`, the mean over `S` of `ker (·, V') / ker (·, V)` at the fine weight `W`
    is the integral of `W` over the links of `S` under the kernel at `V'` over the same under
    the kernel at `V`. -/
theorem stepSetCondExpectW_kernel_ratio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) V U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V' U /
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V U := by
  have halg : ∀ k k' w c : ℝ, k ≠ 0 → k * w * (c * (k' / k)) = k' * w * c :=
    fun k k' w c hk ↦ by
      rw [mul_div_assoc', mul_div_assoc', div_eq_iff hk]
      ring
  rw [stepSetCondExpectW_eq_div G hs]
  congr 1
  unfold stepSetIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  exact halg _ _ _ _ (stapledBlockKer_pos G hs a (patchLinks S u U) V).ne'

/-- At the coupling zero the integral of Wilson's weight over a set is the partition integral of
    the set at the coupling of the weight. -/
theorem stepSetIntegral_zero_wilson_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (V : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (wilsonBoltzmann4D s β) V U =
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S V U := by
  have h0 : ∀ U' : Link4D Nf → G, wilsonBoltzmann4D s 0 U' = 1 := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [zero_mul, Real.exp_zero]
  unfold stepSetIntegral stepSetPartition
  simp only [h0, mul_one]

/-- **AT WILSON'S WEIGHT**: the mean over `S` of `ker (·, V') / ker (·, V)` at the coarse field
    `V` is the quotient of the partition integrals of the set at `V'` and at `V`. -/
theorem stepSetCondExpect_kernel_ratio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) V U =
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S V' U /
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S V U := by
  rw [← stepSetCondExpectW_wilson G hs a β S _ V U,
    stepSetCondExpectW_kernel_ratio G hs a (wilsonBoltzmann4D s β) S V V' U,
    stepSetIntegral_zero_wilson_eq G s a β S V' U, stepSetIntegral_zero_wilson_eq G s a β S V U]

/-! ## Section 2. The quotient of a set -/

/-- THE QUOTIENT OF THE SET. At the coarse field `V`, the mean over the links of `S` at the fine
    weight `W` of `ker (·, V') / ker (·, V)`, a function of the fine links off `S`: by
    `setKernelRatio_eq` it is the integral of `W` over the links of `S` under the kernel at `V'`
    over the same integral under the kernel at `V`. -/
def setKernelRatio (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (V V' : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
    (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' /
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) V U

/-- The quotient of the set is the quotient of two integrals over the set. -/
theorem setKernelRatio_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V V' U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V' U /
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W V U :=
  stepSetCondExpectW_kernel_ratio G hs a W S V V' U

/-- The quotient of the kernels at two coarse fields is a measurable, bounded, nonnegative
    function of the fine field. -/
private lemma kerQuot_props (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (V V0 : Link4D Nc → G) :
    ∃ Mq : ℝ,
      Measurable (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) ∧
      (∀ U' : Link4D Nf → G, |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0| ≤ Mq) ∧
      ∀ U' : Link4D Nf → G, 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 := by
  have hc : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).div
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V0)
      fun U' ↦ (stapledBlockKer_pos G hs a U' V0).ne'
  have hp' : ∀ U' : Link4D Nf → G, 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 := fun U' ↦
    div_pos (stapledBlockKer_pos G hs a U' V) (stapledBlockKer_pos G hs a U' V0)
  obtain ⟨_, Mq, -, hb⟩ := exists_pos_bounds hc hp'
  exact ⟨Mq, hc.measurable,
    fun U' ↦ abs_le.mpr ⟨by linarith [hp' U', (hb U').2], (hb U').2⟩,
    fun U' ↦ (hp' U').le⟩

/-- The quotient of the set is measurable in the fine field. -/
theorem measurable_setKernelRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V' : Link4D Nc → G) :
    Measurable (fun U : Link4D Nf → G ↦
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V V' U) := by
  obtain ⟨Mq, hqm, -, -⟩ := kerQuot_props G (Nf := Nf) hs a V' V
  unfold setKernelRatio
  exact measurable_stepSetCondExpectW G hs a hW S hqm V

/-- The quotient of the set is nonnegative. -/
theorem setKernelRatio_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    0 ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V V' U := by
  obtain ⟨Mq, hqm, hqb, hq0⟩ := kerQuot_props G (Nf := Nf) hs a V' V
  unfold setKernelRatio
  exact stepSetCondExpectW_nonneg G hs a hW hWpos S hqm hqb hq0 V U

/-- The quotient of the set is bounded over the fine fields. -/
theorem exists_abs_setKernelRatio_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V' : Link4D Nc → G) :
    ∃ Mq : ℝ, ∀ U : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V V' U| ≤ Mq := by
  obtain ⟨Mq, hqm, hqb, -⟩ := kerQuot_props G (Nf := Nf) hs a V' V
  refine ⟨Mq, fun U ↦ ?_⟩
  unfold setKernelRatio
  exact abs_stepSetCondExpectW_le G hs a hW hWpos S hqm hqb V U

/-- From a bound of a product by a square: `km / k0 ≤ E (k0 / kp)`. -/
private lemma quot_le_of_mul_le {k0 kp km E : ℝ} (hk0 : 0 < k0) (hkp : 0 < kp)
    (h : kp * km ≤ E * k0 ^ 2) : km / k0 ≤ E * (k0 / kp) := by
  have e : E * (k0 / kp) * k0 = E * k0 ^ 2 / kp := by ring
  rw [div_le_iff₀ hk0, e, le_div_iff₀ hkp]
  linarith [mul_comm kp km]

/-- Kantorovich's inequality for a pair: for `x y = 1` and `x` between `lo` and `hi` with
    `lo hi = 1`: `x + y ≤ lo + hi`. -/
private lemma add_le_of_between_of_mul_eq_one {x y lo hi : ℝ} (hx : 0 < x) (hxy : x * y = 1)
    (hlh : lo * hi = 1) (h1 : lo ≤ x) (h2 : x ≤ hi) : x + y ≤ lo + hi := by
  have h := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have h5 : x * (x + y) ≤ x * (lo + hi) := by nlinarith [h, hxy, hlh]
  exact le_of_mul_le_mul_left h5 hx

/-- **THE QUOTIENT OF THE SET AT EVERY OUTSIDE FROM BOUNDS OF THE KERNEL AT EVERY FINE FIELD.** If
    at every fine field the kernel at `Vp` lies between `exp (-K₁)` and `exp K₁` times the
    kernel at `V0` and the product of the kernels at `Vp` and `Vm` is at most `exp (2 K)` times
    the square of the kernel at `V0`, then at every outside the quotient of the set at `Vp`
    lies between `exp (-K₁)` and `exp K₁`, and the product of the quotients of the set at `Vp`
    and at `Vm` is at most `exp (2 K) cosh K₁ ^ 2`. -/
theorem setKernelRatio_bounds_of_kernel_bounds (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V0 Vp Vm : Link4D Nc → G) {K₁ K : ℝ}
    (hker : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp (2 * K) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2)
    (U : Link4D Nf → G) :
    Real.exp (-K₁) ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ∧
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ≤ Real.exp K₁ ∧
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U ≤
        Real.exp (2 * K) * Real.cosh K₁ ^ 2 := by
  have hkpos : ∀ (V : Link4D Nc → G) (U' : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V := fun V U' ↦
    stapledBlockKer_pos G hs a U' V
  obtain ⟨Mp, hp_m, hp_b, -⟩ := kerQuot_props G (Nf := Nf) hs a Vp V0
  obtain ⟨_, hm_m, hm_b, -⟩ := kerQuot_props G (Nf := Nf) hs a Vm V0
  obtain ⟨Mr, hr_m, hr_b, hr_0⟩ := kerQuot_props G (Nf := Nf) hs a V0 Vp
  have hlh : Real.exp (-K₁) * Real.exp K₁ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlo0 : 0 < Real.exp (-K₁) := Real.exp_pos _
  have hE0 : 0 ≤ Real.exp (2 * K) := (Real.exp_pos _).le
  -- the pointwise bounds of the three quotients
  have hq_lo : ∀ U' : Link4D Nf → G, Real.exp (-K₁) ≤
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 := fun U' ↦
    (le_div_iff₀ (hkpos V0 U')).mpr (hker U').1
  have hq_hi : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤ Real.exp K₁ := fun U' ↦
    (div_le_iff₀ (hkpos V0 U')).mpr (hker U').2.1
  have hq_m : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
        Real.exp (2 * K) * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp) := fun U' ↦
    quot_le_of_mul_le (hkpos V0 U') (hkpos Vp U') (hker U').2.2
  have hq_sum : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 +
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
        Real.exp (-K₁) + Real.exp K₁ := fun U' ↦ by
    have hxy : stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp) = 1 := by
      rw [div_mul_div_comm, mul_comm (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp),
        div_self (mul_pos (hkpos Vp U') (hkpos V0 U')).ne']
    exact add_le_of_between_of_mul_eq_one (div_pos (hkpos Vp U') (hkpos V0 U')) hxy hlh
      (hq_lo U') (hq_hi U')
  -- the means over the set of the three quotients
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
      (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) V0 U := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
      (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) V0 U := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
      (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp) V0 U := ⟨_, rfl⟩
  have hcabs : ∀ c : ℝ, ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ c) U'| ≤ |c| :=
    fun _ _ ↦ le_rfl
  have hx_lo : Real.exp (-K₁) ≤ x := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos S measurable_const hp_m
      (hcabs (Real.exp (-K₁))) hp_b hq_lo V0 U
    rw [stepSetCondExpectW_const G hs a hW hWpos S (Real.exp (-K₁)) V0 U] at h
    rw [hx]
    exact h
  have hx_hi : x ≤ Real.exp K₁ := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos S hp_m measurable_const hp_b
      (hcabs (Real.exp K₁)) hq_hi V0 U
    rw [stepSetCondExpectW_const G hs a hW hWpos S (Real.exp K₁) V0 U] at h
    rw [hx]
    exact h
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact stepSetCondExpectW_nonneg G hs a hW hWpos S hr_m hr_b hr_0 V0 U
  have hEr_m : Measurable (fun U' : Link4D Nf → G ↦ Real.exp (2 * K) *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp)) := hr_m.const_mul _
  have hEr_b : ∀ U' : Link4D Nf → G, |Real.exp (2 * K) *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp)| ≤ Real.exp (2 * K) * Mr :=
    fun U' ↦ by
      rw [abs_mul, abs_of_nonneg hE0]
      exact mul_le_mul_of_nonneg_left (hr_b U') hE0
  have hy_le : y ≤ Real.exp (2 * K) * z := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos S hm_m hEr_m hm_b hEr_b hq_m V0 U
    rw [stepSetCondExpectW_const_mul G s a W S (Real.exp (2 * K)) _ V0 U] at h
    rw [hy, hz]
    exact h
  have hsum_m : Measurable (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 +
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp) := hp_m.add hr_m
  have hsum_b : ∀ U' : Link4D Nf → G,
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 +
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp| ≤ Mp + Mr := fun U' ↦
    (abs_add_le _ _).trans (add_le_add (hp_b U') (hr_b U'))
  have hxz : x + z ≤ Real.exp (-K₁) + Real.exp K₁ := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos S hsum_m measurable_const hsum_b
      (hcabs (Real.exp (-K₁) + Real.exp K₁)) hq_sum V0 U
    rw [stepSetCondExpectW_const G hs a hW hWpos S (Real.exp (-K₁) + Real.exp K₁) V0 U,
      stepSetCondExpectW_add G hs a hW hWpos S hp_m hr_m hp_b hr_b V0 U] at h
    rw [hx, hz]
    exact h
  have hx0 : 0 < x := lt_of_lt_of_le hlo0 hx_lo
  have hcosh : Real.exp (-K₁) + Real.exp K₁ = 2 * Real.cosh K₁ := by
    rw [Real.cosh_eq]
    ring
  have hprod : x * y ≤ Real.exp (2 * K) * Real.cosh K₁ ^ 2 := by
    have h1 : x * y ≤ x * (Real.exp (2 * K) * z) := mul_le_mul_of_nonneg_left hy_le hx0.le
    have h2 : x * z ≤ Real.cosh K₁ ^ 2 := by
      have h3 : x * z ≤ ((x + z) / 2) ^ 2 := by nlinarith [sq_nonneg (x - z)]
      have h4 : ((x + z) / 2) ^ 2 ≤ Real.cosh K₁ ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hxz, hcosh]) 2
      exact h3.trans h4
    have h5 := mul_le_mul_of_nonneg_left h2 hE0
    calc x * y ≤ x * (Real.exp (2 * K) * z) := h1
      _ = Real.exp (2 * K) * (x * z) := by ring
      _ ≤ Real.exp (2 * K) * Real.cosh K₁ ^ 2 := h5
  unfold setKernelRatio
  rw [← hx, ← hy]
  exact ⟨hx_lo, hx_hi, hprod⟩

/-! ## Section 3. The law of the fine field of a step -/

/-- A nonnegative integrable density of positive mass, divided by its mass, is the density of a
    probability measure. -/
private lemma tilt_isProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ρ : Ω → ℝ}
    (hρi : Integrable ρ μ) (hρ0 : ∀ ω, 0 ≤ ρ ω) (hZ : 0 < ∫ ω, ρ ω ∂μ) :
    IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂μ)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hρi.div_const _)
      (Filter.Eventually.of_forall fun ω ↦ div_nonneg (hρ0 ω) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- The integral under the normalised density is the weighted integral over the mass. -/
private lemma tilt_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ρ : Ω → ℝ}
    (hρm : Measurable ρ) (hρ0 : ∀ ω, 0 ≤ ρ ω) (hZ : 0 < ∫ ω, ρ ω ∂μ) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂μ)) =
      (∫ ω, ρ ω * f ω ∂μ) / ∫ ω, ρ ω ∂μ := by
  have hd : Measurable fun ω ↦ ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂μ) :=
    (hρm.div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂μ)).toReal • f ω = ρ ω * f ω / ∫ x, ρ x ∂μ
  rw [ENNReal.toReal_ofReal (div_nonneg (hρ0 ω) hZ.le), smul_eq_mul, div_mul_eq_mul_div]

/-- THE LAW OF THE FINE FIELD OF ONE BLOCK STEP at the fine weight `W` and the coarse field `V0`:
    the Haar measure of the fine links with the density `ker (·, V0) W` over its integral, the
    weight `stepStapledWeight G s a W V0` of the step. -/
def stepLaw (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (V0 : Link4D Nc → G) :
    Measure (Link4D Nf → G) :=
  (linkHaar4D G Nf).withDensity fun U ↦ ENNReal.ofReal
    (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U /
      ∫ x, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a x V0 * W x ∂(linkHaar4D G Nf))

/-- The law of the fine field of a step is a probability measure. -/
theorem stepLaw_isProbabilityMeasure (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (V0 : Link4D Nc → G) :
    IsProbabilityMeasure (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) := by
  have hρc : Continuous (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U) :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V0).mul hW
  have hρ0 : ∀ U : Link4D Nf → G,
      0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U := fun U ↦
    (mul_pos (stapledBlockKer_pos G hs a U V0) (hWpos U)).le
  have hZ : 0 < ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U
      ∂(linkHaar4D G Nf) := stepStapledWeight_pos G hs a hW hWpos V0
  exact tilt_isProbability (linkHaar4D G Nf) (integrable_continuous_linkHaar4D G hρc) hρ0 hZ

/-- The integral under the law of the fine field of a step is the mean of one step at the
    weight (`weightCondFluctExpect` of root 845). -/
theorem integral_stepLaw (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (V0 : Link4D Nc → G) (f : (Link4D Nf → G) → ℝ) :
    ∫ U, f U ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) =
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W f V0 := by
  have hρc : Continuous (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U) :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V0).mul hW
  have hρ0 : ∀ U : Link4D Nf → G,
      0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U := fun U ↦
    (mul_pos (stapledBlockKer_pos G hs a U V0) (hWpos U)).le
  have hZ : 0 < ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U
      ∂(linkHaar4D G Nf) := stepStapledWeight_pos G hs a hW hWpos V0
  refine (tilt_integral (linkHaar4D G Nf) hρc.measurable hρ0 hZ f).trans ?_
  change (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U * f U
        ∂(linkHaar4D G Nf)) /
      (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U ∂(linkHaar4D G Nf)) =
    (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * (W U * f U)
        ∂(linkHaar4D G Nf)) /
      (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V0 * W U ∂(linkHaar4D G Nf))
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact mul_assoc _ _ _

/-- A bounded measurable function is integrable under the law of the fine field of a step. -/
theorem integrable_stepLaw_of_bounded (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (V0 : Link4D Nc → G) {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ U, |f U| ≤ B) :
    Integrable f (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  exact (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs]
      exact hb U)

/-- **THE MEAN OF THE QUOTIENT OF A SET UNDER THE LAW OF A STEP IS THE QUOTIENT OF THE TWO WEIGHTS
    OF THE STEP.** For every set `S` of fine links: under the law of the fine field of the step
    at `V0`, the integral of the quotient of the set from `V0` to `V` is
    `stepStapledWeight G s a W V / stepStapledWeight G s a W V0`. -/
theorem integral_stepLaw_setKernelRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V0 V : Link4D Nc → G) :
    ∫ U, setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 V U
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0 := by
  obtain ⟨Mq, hqm, hqb, -⟩ := kerQuot_props G (Nf := Nf) hs a V V0
  have ht := stepSetCondExpectW_tower G hs a hW hWpos S (fun _ : Link4D Nf ↦ True)
    (fun _ _ ↦ trivial) hqm hqb V0 (fun _ : Link4D Nf ↦ (1 : G))
  have halg : ∀ k0 kV wU : ℝ, k0 ≠ 0 → k0 * (wU * (kV / k0)) = kV * wU :=
    fun k0 kV wU hk0 ↦ by
      rw [mul_left_comm, mul_div_cancel₀ _ hk0, mul_comm]
  have hratio : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) V0 =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0 := by
    unfold weightCondFluctExpect
    congr 1
    unfold stepStapledWeight
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact halg _ _ _ (stapledBlockKer_pos G hs a U V0).ne'
  rw [integral_stepLaw G hs a hW hWpos V0
      (fun U ↦ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 V U),
    ← stepSetCondExpectW_true_eq G hs a W _ V0 (fun _ : Link4D Nf ↦ (1 : G))]
  unfold setKernelRatio
  rw [ht, stepSetCondExpectW_true_eq G hs a W _ V0 (fun _ : Link4D Nf ↦ (1 : G)), hratio]

/-! ## Section 4. The passage from the means over a set to the whole weight of a step -/

/-- **THE PASSAGE WITH A RANGE ON A GOOD SET AND A WIDER RANGE OFF IT.** A continuous positive
    fine weight `W`, a set `S` of fine links, three coarse fields `Vp`, `Vm`, `V0`, and a bounded
    measurable `χ` whose mean under one step at the weight `W` and the coarse field `V0` is at
    most `p`. If at every fine field either `χ = 0`, the quotient of the set at `Vp` lies in
    `[α, exp w α]` and the product of the quotients of the set at `Vp` and at `Vm` is at most
    `exp (-2 sd)`, or `χ ≥ 1`, the quotient at `Vp` lies in `[exp (-k) α, exp (w + k) α]` and
    the product is at most `exp (2 K)`, then the second difference of minus the logarithm of the
    weight of the step is at least

        2 sd - w² / 4 - 2 p (exp (K + sd) cosh (K + sd + w / 2 + k) - 1). -/
theorem neg_log_stepStapledWeight_secondDifference_ge_of_set_means (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vp Vm V0 : Link4D Nc → G)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) {Bχ : ℝ} (hχb : ∀ U, |χ U| ≤ Bχ)
    {α w k sd K p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hk : 0 ≤ k) (hsK : -sd ≤ K) (hp : 0 ≤ p)
    (hχp : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W χ V0 ≤ p)
    (hcase : ∀ U : Link4D Nf → G,
      (χ U = 0 ∧ α ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ∧
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ≤ Real.exp w * α ∧
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U ≤ Real.exp (-(2 * sd))) ∨
      (1 ≤ χ U ∧ Real.exp (-k) * α ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ∧
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ≤ Real.exp (w + k) * α ∧
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U ≤ Real.exp (2 * K))) :
    2 * sd - w ^ 2 / 4 -
        2 * p * (Real.exp (K + sd) * Real.cosh (K + sd + w / 2 + k) - 1) ≤
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
        2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  obtain ⟨MA, hMA⟩ := exists_abs_setKernelRatio_le G hs a hW hWpos S V0 Vp
  obtain ⟨MB, hMB⟩ := exists_abs_setKernelRatio_le G hs a hW hWpos S V0 Vm
  have hZ0 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have hZp := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vp
  have hZm := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vm
  have hχp' : ∫ U, χ U ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) ≤ p := by
    rw [integral_stepLaw G hs a hW hWpos V0 χ]
    exact hχp
  have hBpos : 0 < ∫ U, setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U
      ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) := by
    rw [integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vm]
    exact div_pos hZm hZ0
  have h := neg_log_add_neg_log_ge_of_two_ranges (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)
    (integrable_stepLaw_of_bounded G hs a hW hWpos V0
      (measurable_setKernelRatio G hs a hW S V0 Vp) hMA)
    (integrable_stepLaw_of_bounded G hs a hW hWpos V0
      (measurable_setKernelRatio G hs a hW S V0 Vm) hMB)
    (integrable_stepLaw_of_bounded G hs a hW hWpos V0 hχm hχb) hα hw hk hsK hp hχp'
    (fun U ↦ setKernelRatio_nonneg G hs a hW hWpos S V0 Vm U) hBpos hcase
  rw [integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vp,
    integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vm,
    Real.log_div hZp.ne' hZ0.ne', Real.log_div hZm.ne' hZ0.ne'] at h
  linarith

/-- **THE PASSAGE WITH ONE RANGE AT EVERY OUTSIDE AND A WEIGHTED EXCEPTION.** A continuous positive
    fine weight `W`, a set `S` of fine links, three coarse fields `Vp`, `Vm`, `V0`, and a bounded
    measurable `χ ≥ 0` whose mean under one step at the weight `W` and the coarse field `V0` is
    at most `p`. If at every fine field the quotient of the set at `Vp` lies in `[α, exp w α]`
    and the product of the quotients of the set at `Vp` and at `Vm` is at most
    `exp (-2 sd) + (exp (2 K) - exp (-2 sd)) χ`, then the second difference of minus the
    logarithm of the weight of the step is at least

        2 sd - w² / 4 - p exp (w / 2) (exp (2 (K + sd)) - 1). -/
theorem neg_log_stepStapledWeight_secondDifference_ge_of_set_range (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vp Vm V0 : Link4D Nc → G)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) {Bχ : ℝ} (hχb : ∀ U, |χ U| ≤ Bχ)
    (hχ0 : ∀ U, 0 ≤ χ U)
    {α w sd K p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hsK : -sd ≤ K) (hp : 0 ≤ p)
    (hχp : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W χ V0 ≤ p)
    (hlo : ∀ U : Link4D Nf → G,
      α ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U)
    (hhi : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U ≤ Real.exp w * α)
    (hprod : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U ≤
        Real.exp (-(2 * sd)) + (Real.exp (2 * K) - Real.exp (-(2 * sd))) * χ U) :
    2 * sd - w ^ 2 / 4 - p * Real.exp (w / 2) * (Real.exp (2 * (K + sd)) - 1) ≤
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
        2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  obtain ⟨MA, hMA⟩ := exists_abs_setKernelRatio_le G hs a hW hWpos S V0 Vp
  obtain ⟨MB, hMB⟩ := exists_abs_setKernelRatio_le G hs a hW hWpos S V0 Vm
  have hZ0 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have hZp := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vp
  have hZm := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vm
  have hχp' : ∫ U, χ U ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) ≤ p := by
    rw [integral_stepLaw G hs a hW hWpos V0 χ]
    exact hχp
  have hBpos : 0 < ∫ U, setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U
      ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) := by
    rw [integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vm]
    exact div_pos hZm hZ0
  have h := neg_log_add_neg_log_ge_of_mul_le_of_range
    (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)
    (integrable_stepLaw_of_bounded G hs a hW hWpos V0
      (measurable_setKernelRatio G hs a hW S V0 Vp) hMA)
    (integrable_stepLaw_of_bounded G hs a hW hWpos V0
      (measurable_setKernelRatio G hs a hW S V0 Vm) hMB)
    (integrable_stepLaw_of_bounded G hs a hW hWpos V0 hχm hχb) hα hw hsK hp hlo hhi
    (fun U ↦ setKernelRatio_nonneg G hs a hW hWpos S V0 Vm U) hBpos hχ0 hχp' hprod
  rw [integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vp,
    integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vm,
    Real.log_div hZp.ne' hZ0.ne', Real.log_div hZm.ne' hZ0.ne'] at h
  linarith

/-- **A RANGE FROM AN OSCILLATION.** A function with values at least `exp (-K₁)` whose values at
    any two points differ by at most `osc`, with `2 osc exp K₁ ≤ 1`, takes its values in
    `[α, exp (4 osc exp K₁) α]` for a number `α > 0`. -/
theorem exists_range_of_oscillation {Ω : Type*} [Nonempty Ω] {r : Ω → ℝ} {K₁ osc : ℝ}
    (hosc0 : 0 ≤ osc) (hlo : ∀ ω, Real.exp (-K₁) ≤ r ω)
    (hosc : ∀ ω ω', |r ω - r ω'| ≤ osc) (hsmall : 2 * osc * Real.exp K₁ ≤ 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ ω, α ≤ r ω ∧ r ω ≤ Real.exp (4 * osc * Real.exp K₁) * α := by
  obtain ⟨ω₀⟩ := (inferInstance : Nonempty Ω)
  have hlh : Real.exp (-K₁) * Real.exp K₁ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- `osc ≤ exp (-K₁) / 2`
  have h1 : 2 * osc ≤ Real.exp (-K₁) := by
    have h := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-K₁)).le
    have e : 2 * osc * Real.exp K₁ * Real.exp (-K₁) = 2 * osc := by
      rw [mul_assoc, mul_comm (Real.exp K₁), hlh, mul_one]
    linarith
  have hα : 0 < r ω₀ - osc := by
    have h2 := hlo ω₀
    have h3 : 0 < Real.exp (-K₁) := Real.exp_pos _
    linarith
  -- `1 ≤ 2 exp K₁ α`
  have hαE : 1 ≤ 2 * Real.exp K₁ * (r ω₀ - osc) := by
    have h2 := hlo ω₀
    have h4 : Real.exp (-K₁) / 2 ≤ r ω₀ - osc := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * Real.exp K₁)
    have e : 2 * Real.exp K₁ * (Real.exp (-K₁) / 2) = 1 := by
      rw [mul_div_assoc', mul_assoc, mul_comm (Real.exp K₁), hlh, mul_one]
      norm_num
    linarith
  refine ⟨r ω₀ - osc, hα, fun ω ↦ ⟨?_, ?_⟩⟩
  · have h := (abs_le.mp (hosc ω ω₀)).1
    linarith
  · have h := (abs_le.mp (hosc ω ω₀)).2
    have h6 := Real.add_one_le_exp (4 * osc * Real.exp K₁)
    have h7 : (4 * osc * Real.exp K₁ + 1) * (r ω₀ - osc) ≤
        Real.exp (4 * osc * Real.exp K₁) * (r ω₀ - osc) :=
      mul_le_mul_of_nonneg_right h6 hα.le
    have h8 : 2 * osc ≤ 4 * osc * Real.exp K₁ * (r ω₀ - osc) := by
      have h9 := mul_le_mul_of_nonneg_left hαE (by linarith : (0 : ℝ) ≤ 2 * osc)
      have e : 2 * osc * (2 * Real.exp K₁ * (r ω₀ - osc)) =
          4 * osc * Real.exp K₁ * (r ω₀ - osc) := by ring
      linarith
    nlinarith [h, h7, h8]

/-! ## Section 5. The mixed passage: the weight of a step at four coarse fields -/

/-- The kernel at four coarse fields that exchange their values link by link: if at every coarse
    link the pair of values of `V11`, `V00` is the pair of values of `V10`, `V01`, the products
    of the kernels agree. -/
theorem stapledBlockKer_mul_eq_of_exchange (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (U : Link4D Nf → G) (V00 V10 V01 V11 : Link4D Nc → G)
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V11 *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V00 =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V10 *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V01 := by
  unfold stapledBlockKer
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rcases hex ℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact mul_comm _ _

/-- The mean of one step at the weight `W` and the coarse field `V0` of the quotient of the
    kernels at `V` and at `V0` is the quotient of the two weights of the step. -/
theorem weightCondFluctExpect_kernel_ratio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    (V0 V : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0) V0 =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0 := by
  have halg : ∀ k0 kV wU : ℝ, k0 ≠ 0 → k0 * (wU * (kV / k0)) = kV * wU :=
    fun k0 kV wU hk0 ↦ by
      rw [mul_left_comm, mul_div_cancel₀ _ hk0, mul_comm]
  unfold weightCondFluctExpect
  congr 1
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact halg _ _ _ (stapledBlockKer_pos G hs a U V0).ne'

/-- The arithmetic of the four weights. -/
private lemma fourPoint_arith {z00 z10 z01 z11 m e em : ℝ} (hz00 : 0 < z00) (hz01 : 0 < z01)
    (he : 0 < e) (hem : 0 < em) (heem : em * e = 1)
    (ha_lo : em * m * (z01 / z00) ≤ z11 / z00) (ha_hi : z11 / z00 ≤ e * m * (z01 / z00))
    (hb_lo : em * m ≤ z10 / z00) (hb_hi : z10 / z00 ≤ e * m) :
    em ^ 2 * (z10 * z01) ≤ z11 * z00 ∧ z11 * z00 ≤ e ^ 2 * (z10 * z01) := by
  have h1 : z11 ≤ e * m * z01 := by
    have h := (div_le_iff₀ hz00).mp ha_hi
    have e1 : e * m * (z01 / z00) * z00 = e * m * z01 := by
      rw [mul_assoc, div_mul_cancel₀ z01 hz00.ne']
    linarith
  have h2 : em * m * z01 ≤ z11 := by
    have h := (le_div_iff₀ hz00).mp ha_lo
    have e1 : em * m * (z01 / z00) * z00 = em * m * z01 := by
      rw [mul_assoc, div_mul_cancel₀ z01 hz00.ne']
    linarith
  have h3 : em * m * z00 ≤ z10 := (le_div_iff₀ hz00).mp hb_lo
  have h4 : z10 ≤ e * m * z00 := (div_le_iff₀ hz00).mp hb_hi
  have h5 : m * z00 ≤ e * z10 := by
    have h := mul_le_mul_of_nonneg_left h3 he.le
    have e2 : e * (em * m * z00) = em * e * (m * z00) := by ring
    rw [e2, heem, one_mul] at h
    exact h
  have h9 : em * z10 ≤ m * z00 := by
    have h := mul_le_mul_of_nonneg_left h4 hem.le
    have e4 : em * (e * m * z00) = em * e * (m * z00) := by ring
    rw [e4, heem, one_mul] at h
    exact h
  constructor
  · have h11 := mul_le_mul_of_nonneg_right h2 hz00.le
    have h12 := mul_le_mul_of_nonneg_left h9 (mul_pos hem hz01).le
    have e5 : em * m * z01 * z00 = em * z01 * (m * z00) := by ring
    have e6 : em ^ 2 * (z10 * z01) = em * z01 * (em * z10) := by ring
    linarith
  · have h7 := mul_le_mul_of_nonneg_right h1 hz00.le
    have h8 := mul_le_mul_of_nonneg_left h5 (mul_pos he hz01).le
    have e3 : e * m * z01 * z00 = e * z01 * (m * z00) := by ring
    have e6 : e ^ 2 * (z10 * z01) = e * z01 * (e * z10) := by ring
    linarith

/-- **THE MIXED PASSAGE: THE WEIGHT OF A STEP AT FOUR COARSE FIELDS FROM A TWO-SIDED RATIO OF A
    MEAN OVER A SET.** A continuous positive fine weight `W`, a set `S` of fine links and four
    coarse fields with `ker (·, V11) ker (·, V00) = ker (·, V10) ker (·, V01)` at every fine
    field. If the quotient of the kernels at `V01` and `V00` does not read the links of `S`, and
    at every outside the quotient of the set from `V00` to `V10` lies between `exp (-ε) m` and
    `exp ε m`, then the weights `Z = stepStapledWeight G s a W` of the step obey

        exp (-2 ε) Z V10 Z V01 ≤ Z V11 Z V00 ≤ exp (2 ε) Z V10 Z V01. -/
theorem stepStapledWeight_fourPoint_of_set_two_sided (G : Type*) [Group G]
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
    {m ε : ℝ}
    (hlo : ∀ U : Link4D Nf → G,
      Real.exp (-ε) * m ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U)
    (hhi : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U ≤ Real.exp ε * m) :
    Real.exp (-(2 * ε)) * (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 *
          stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) ≤
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 *
          stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 ∧
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 *
          stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 ≤
        Real.exp (2 * ε) * (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 *
          stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) := by
  have hkpos : ∀ (V : Link4D Nc → G) (U' : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V := fun V U' ↦
    stapledBlockKer_pos G hs a U' V
  obtain ⟨M10, h10_m, h10_b, -⟩ := kerQuot_props G (Nf := Nf) hs a V10 V00
  obtain ⟨M01, h01_m, h01_b, h01_0⟩ := kerQuot_props G (Nf := Nf) hs a V01 V00
  obtain ⟨M11, h11_m, h11_b, -⟩ := kerQuot_props G (Nf := Nf) hs a V11 V00
  obtain ⟨MR, hMR⟩ := exists_abs_setKernelRatio_le G hs a hW hWpos S V00 V10
  have hR_m := measurable_setKernelRatio G hs a hW S V00 V10
  have hM01 : 0 ≤ M01 := (abs_nonneg _).trans (h01_b (fun _ ↦ 1))
  -- the quotient at `V11` is the product of the quotients at `V10` and at `V01`
  have hq11 : (fun U' : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V11 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00) =
      fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V10 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00) := funext fun U' ↦ by
    rw [div_mul_div_comm, ← hfac U', mul_div_mul_right _ _ (hkpos V00 U').ne']
  -- the mean over the set of the quotient at `V11`: the pull-out
  have hinner : (fun U' : Link4D Nf → G ↦
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
          (fun U'' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U'' V11 /
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U'' V00) V00 U') =
      fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U' := funext fun U' ↦ by
    rw [hq11]
    exact stepSetCondExpectW_pull_out_off_set G s a W S _ _ V00 U' (fun u ↦ hoff U' u)
  have hT : ∀ F : (Link4D Nf → G) → ℝ,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (fun _ : Link4D Nf ↦ True) F V00
          (fun _ : Link4D Nf ↦ (1 : G)) =
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W F V00 := fun F ↦
    stepSetCondExpectW_true_eq G hs a W F V00 (fun _ : Link4D Nf ↦ (1 : G))
  -- the three means of one step
  have hA : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (fun _ : Link4D Nf ↦ True)
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U') V00
        (fun _ : Link4D Nf ↦ (1 : G)) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    have ht := stepSetCondExpectW_tower G hs a hW hWpos S (fun _ : Link4D Nf ↦ True)
      (fun _ _ ↦ trivial) h11_m h11_b V00 (fun _ : Link4D Nf ↦ (1 : G))
    rw [hinner] at ht
    rw [ht, hT, weightCondFluctExpect_kernel_ratio G hs a W V00 V11]
  have hB : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (fun _ : Link4D Nf ↦ True)
        (fun U' ↦ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U') V00
        (fun _ : Link4D Nf ↦ (1 : G)) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    have ht := stepSetCondExpectW_tower G hs a hW hWpos S (fun _ : Link4D Nf ↦ True)
      (fun _ _ ↦ trivial) h10_m h10_b V00 (fun _ : Link4D Nf ↦ (1 : G))
    unfold setKernelRatio
    rw [ht, hT, weightCondFluctExpect_kernel_ratio G hs a W V00 V10]
  have hC : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (fun _ : Link4D Nf ↦ True)
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00) V00
        (fun _ : Link4D Nf ↦ (1 : G)) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    rw [hT, weightCondFluctExpect_kernel_ratio G hs a W V00 V01]
  -- the measurability and the bounds of the functions under the mean
  have hin_m : Measurable (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U') := h01_m.mul hR_m
  have hin_b : ∀ U' : Link4D Nf → G,
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00 *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U'| ≤ M01 * MR := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (h01_b U') (hMR U') (abs_nonneg _) hM01
  have hc_m : ∀ c : ℝ, Measurable (fun U' : Link4D Nf → G ↦
      c * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00)) := fun c ↦ h01_m.const_mul c
  have hc_b : ∀ c : ℝ, ∀ U' : Link4D Nf → G,
      |c * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V01 /
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V00)| ≤ |c| * M01 := fun c U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h01_b U') (abs_nonneg c)
  have hcabs : ∀ c : ℝ, ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ c) U'| ≤ |c| :=
    fun _ _ ↦ le_rfl
  -- the two bounds of the mean of the quotient at `V11`
  have ha_hi : stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 ≤
      Real.exp ε * m * (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00) := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hin_m
      (hc_m (Real.exp ε * m)) hin_b (hc_b (Real.exp ε * m))
      (fun U' ↦ (mul_le_mul_of_nonneg_left (hhi U') (h01_0 U')).trans_eq (mul_comm _ _))
      V00 (fun _ : Link4D Nf ↦ (1 : G))
    rw [stepSetCondExpectW_const_mul G s a W (fun _ : Link4D Nf ↦ True) (Real.exp ε * m) _ V00
      (fun _ : Link4D Nf ↦ (1 : G)), hA, hC] at h
    exact h
  have ha_lo : Real.exp (-ε) * m * (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00) ≤
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
      (hc_m (Real.exp (-ε) * m)) hin_m (hc_b (Real.exp (-ε) * m)) hin_b
      (fun U' ↦ (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (hlo U') (h01_0 U')))
      V00 (fun _ : Link4D Nf ↦ (1 : G))
    rw [stepSetCondExpectW_const_mul G s a W (fun _ : Link4D Nf ↦ True) (Real.exp (-ε) * m) _
      V00 (fun _ : Link4D Nf ↦ (1 : G)), hA, hC] at h
    exact h
  -- the two bounds of the mean of the quotient of the set
  have hb_hi : stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 ≤ Real.exp ε * m := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hR_m
      measurable_const hMR (hcabs (Real.exp ε * m)) hhi V00 (fun _ : Link4D Nf ↦ (1 : G))
    rw [stepSetCondExpectW_const G hs a hW hWpos (fun _ : Link4D Nf ↦ True) (Real.exp ε * m)
      V00 (fun _ : Link4D Nf ↦ (1 : G)), hB] at h
    exact h
  have hb_lo : Real.exp (-ε) * m ≤ stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10 /
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00 := by
    have h := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
      measurable_const hR_m (hcabs (Real.exp (-ε) * m)) hMR hlo V00
      (fun _ : Link4D Nf ↦ (1 : G))
    rw [stepSetCondExpectW_const G hs a hW hWpos (fun _ : Link4D Nf ↦ True)
      (Real.exp (-ε) * m) V00 (fun _ : Link4D Nf ↦ (1 : G)), hB] at h
    exact h
  have heem : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE2 : Real.exp (2 * ε) = Real.exp ε ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hE2m : Real.exp (-(2 * ε)) = Real.exp (-ε) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hE2, hE2m]
  exact fourPoint_arith (stepStapledWeight_pos G hs a hW hWpos V00)
    (stepStapledWeight_pos G hs a hW hWpos V01) (Real.exp_pos ε) (Real.exp_pos (-ε)) heem
    ha_lo ha_hi hb_lo hb_hi

/-- **THE MIXED SECOND DIFFERENCE OF MINUS THE LOGARITHM OF THE WEIGHT OF A STEP.** Under the
    hypotheses of `stepStapledWeight_fourPoint_of_set_two_sided`:
    `|log Z V11 - log Z V10 - log Z V01 + log Z V00| ≤ 2 ε`. -/
theorem abs_log_stepStapledWeight_fourPoint_le (G : Type*) [Group G]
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
    {m ε : ℝ}
    (hlo : ∀ U : Link4D Nf → G,
      Real.exp (-ε) * m ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U)
    (hhi : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V00 V10 U ≤ Real.exp ε * m) :
    |Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V11) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V10) -
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V01) +
        Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V00)| ≤ 2 * ε := by
  obtain ⟨hlow, hupp⟩ := stepStapledWeight_fourPoint_of_set_two_sided G hs a hW hWpos S
    V00 V10 V01 V11 hfac hoff hlo hhi
  have hZ00 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V00
  have hZ10 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V10
  have hZ01 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V01
  have hZ11 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V11
  have h1 := Real.log_le_log (mul_pos hZ11 hZ00) hupp
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos (-(2 * ε))) (mul_pos hZ10 hZ01)) hlow
  rw [Real.log_mul hZ11.ne' hZ00.ne', Real.log_mul (Real.exp_pos _).ne'
    (mul_pos hZ10 hZ01).ne', Real.log_exp, Real.log_mul hZ10.ne' hZ01.ne'] at h1
  rw [Real.log_mul hZ11.ne' hZ00.ne', Real.log_mul (Real.exp_pos _).ne'
    (mul_pos hZ10 hZ01).ne', Real.log_exp, Real.log_mul hZ10.ne' hZ01.ne'] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
