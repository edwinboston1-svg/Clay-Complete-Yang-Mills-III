/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
import Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
/-!
# The second difference of the regional free energy from below by the box law at one exterior

Namespace
`Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regTreeGaugePartition` (root 898): the integral over the fine links of a region, at fixed
values `W_out` of the links outside it, of the stapled block kernel times Wilson's weight;
`regFreeSecondDiff` (root 2253): the second difference over three coarse fields of minus its
logarithm; `regOffChartRatio` (root 911): the share of that integral off the chart event of
the region; the box integral of `exp (-regStapledChartNegLogDensity)` (root 852), which is the
part on the chart event (root 901).

## What it proves

1. `abs_sum_stapledLinkAct_rightMove_le`, `sum_stapledLinkAct_pair_rightMove_le`: for coarse
   fields `V w`, `V w⁻¹` (link by link) the sum over the coarse links of the first differences
   of the link action is at most `∑ |a| ‖1‖ ‖ρ (w ℓ) - 1‖` in absolute value, and the sum of
   the second differences is at most `∑ |a| ‖1‖ ‖ρ (w ℓ) - 1‖²`.
2. `stapledBlockKer_rightMove_bounds`: with `K₁`, `K2` bounds of those two sums, at every fine
   field: `exp (-K₁) ker(V) ≤ ker(V w) ≤ exp K₁ ker(V)` and
   `ker(V w) ker(V w⁻¹) ≤ exp K2 ker(V)²`.
3. `scaled_add_le_of_between`: for `x₀, lam, t₁ > 0` with `t₁ x₀ ≤ lam xp ≤ t₂ x₀`,
   `t₁ t₂ ≤ Q`, `xp xm ≤ Q x₀²`: `lam xp + xm / lam ≤ (t₁ + Q / t₁) x₀`.
4. `regFreeSecondDiff_ge_of_box_law_of_kernel_bounds`: at one exterior `W_out` and three coarse
   fields `Vp`, `Vm`, `V0`, if at every fine field
   `exp (-K₁) ker(V0) ≤ ker(Vp) ≤ exp K₁ ker(V0)` and `ker(Vp) ker(Vm) ≤ exp (2 K) ker(V0)²`,
   and the box integrals of the regional chart density obey
   `-log box(V0) + c ≤ (-log box(Vp) - log box(Vm)) / 2` with `-c ≤ K`, then

       2 c - 2 p (exp (K + c) cosh (K + c + 2 K₁) - 1) ≤ regFreeSecondDiff Vm V0 Vp,

   `p = regOffChartRatio` at `V0` and `W_out`.

## The row

The joint midpoint inequality of the regional chart potential (roots 2358, 2368) and its
defect in the coarse displacement give the midpoint law of the BOX integral of the region
with a defect `c`. The partition integral of the region is the box integral times
`haarChartConst^K` plus the part off the chart event. Statement 4 carries the law of the box
to the partition integral at the SAME exterior: no range over exteriors enters. Off the
chart event the kernel ratios are bounded at every fine field by statement 2, and the part
off the chart enters with its share `p` at the middle field.

## The constants at the values the hypotheses force

For small arguments `exp (K + c) cosh (K + c + 2 K₁) - 1` is `(K + c) + 2 K₁²` to the leading
order. With `K₁` of the first order and `K`, `c` of the second order in the displacement of
the coarse field, the loss `2 p ((K + c) + 2 K₁²)` is of the second order with the factor
`p`: at `p ≤ 1/8` and `K + c + 2 K₁² ≤ 2 c` it is at most `c / 2`. For a right move
`w ℓ = exp (t X ℓ)` with `‖ρ (w ℓ) - 1‖ ≤ t ‖X ℓ‖`: `K₁ ≤ |a| ‖1‖ t ∑ ‖X ℓ‖` and
`2 K ≤ |a| ‖1‖ t² ∑ ‖X ℓ‖²`; the sum `∑ ‖X ℓ‖` over the `n` coarse links that move is at most
`√n (∑ ‖X ℓ‖²)^(1/2)`, so `K₁² ≤ a² ‖1‖² n t² ∑ ‖X ℓ‖²`: against a defect
`c = (a / 9792) t² Q` of the curl form `Q` the term `2 K₁²` asks
`2 p a ‖1‖² n ∑ ‖X ℓ‖² ≤ Q / 19584`.

## The controls

`p = 0` (no weight off the chart): the bound is `2 c`, the defect of the box doubled, which
is the second difference of the box integrals. `K₁ = 0` and `K = -c`: the bound is `2 c` at
every `p`. With `Vp = Vm = V0`: `K₁ = 0`, `K = 0`, `c = 0` are admitted and the bound reads
`0 ≤ 0`.

## The field it works towards

The stiffness from below of the first integrated slice (the lower half of part (d1) of the
rung theorem, the plan of the seven statements, section 3): the midpoint modulus from below
of minus the logarithm of the integrated slice of a region at every exterior. On the way to
the fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top (the moment clause
of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root
1594).

## The names it supplies

`abs_sum_stapledLinkAct_rightMove_le`; `sum_stapledLinkAct_pair_rightMove_le`;
`stapledBlockKer_rightMove_bounds`; `scaled_add_le_of_between`;
`regFreeSecondDiff_ge_of_box_law_of_kernel_bounds`.

## The domain of the statements

Statements 1 and 2: every group with a continuous unitary representation (statement 2: a
compact group with its Borel sigma algebra), every sharpness, every pair of lattices.
Statement 4: every compact connected simple Lie group of the library's structure, lattices
`Nf = 2 Nc`, every region, every background of the chart, every radius below the chart
radius, every sharpness and coupling.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.RegionalFourPointInnerSideStep4D

noncomputable section


/-! ## Section 1. The block kernel along right moves of the coarse field -/

/-- The sum over the coarse links of the first differences of the link action along right
    factors `w ℓ` is at most the sum of `|a| ‖1‖ ‖ρ (w ℓ) - 1‖` in absolute value. -/
theorem abs_sum_stapledLinkAct_rightMove_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (U : Link4D Nf → G)
    (V w : Link4D Nc → G) :
    |∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
        stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))| ≤
      ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ (w ℓ) - 1)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  refine abs_stapledLinkAct_sub_le (fun h ↦ ?_) a U ℓ
  have hh := abs_charPlaq_mul_sub_le_frobNorm R (h * V ℓ) (w ℓ)
  rwa [mul_assoc] at hh

/-- The sum over the coarse links of the second differences of the link action along right
    factors `w ℓ`, `(w ℓ)⁻¹` is at most the sum of `|a| ‖1‖ ‖ρ (w ℓ) - 1‖²`. -/
theorem sum_stapledLinkAct_pair_rightMove_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (U : Link4D Nf → G)
    (V w : Link4D Nc → G) :
    (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
        stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) +
      (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
        stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) ≤
      ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ (w ℓ) - 1) ^ 2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have h := abs_stapledLinkAct_pair_right_le R a U ℓ (V ℓ) (w ℓ)
  have h1 := (abs_le.mp h).1
  linarith only [h1]

/-- **THE BLOCK KERNEL ALONG RIGHT MOVES OF THE COARSE FIELD.** For the coarse fields `V w`,
    `V w⁻¹` (link by link), a bound `K₁` of the sum of `|a| ‖1‖ ‖ρ (w ℓ) - 1‖` and a bound `K2`
    of the sum of `|a| ‖1‖ ‖ρ (w ℓ) - 1‖²`: at every fine field the kernel at `V w` lies
    between `exp (-K₁)` and `exp K₁` times the kernel at `V`, and the product of the kernels
    at `V w` and `V w⁻¹` is at most `exp K2` times the square of the kernel at `V`. -/
theorem stapledBlockKer_rightMove_bounds {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (U : Link4D Nf → G)
    (V w : Link4D Nc → G) {K₁ K2 : ℝ}
    (hK₁ : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ (w ℓ) - 1)) ≤ K₁)
    (hK2 : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ (w ℓ) - 1) ^ 2) ≤ K2) :
    Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (fun ℓ ↦ V ℓ * w ℓ) ∧
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (fun ℓ ↦ V ℓ * w ℓ) ≤
        Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ∧
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (fun ℓ ↦ V ℓ * w ℓ) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
            (fun ℓ ↦ V ℓ * (w ℓ)⁻¹) ≤
        Real.exp K2 * stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ^ 2 := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hpos := stapledBlockKer_pos G (Nf := Nf) (Nc := Nc) hs a U V
  have ep : stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (fun ℓ ↦ V ℓ * w ℓ) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
        Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) :=
    stapledBlockKer_eq_mul_exp_sum_at G hs a U V (fun ℓ ↦ V ℓ * w ℓ)
  have em : stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
        (fun ℓ ↦ V ℓ * (w ℓ)⁻¹) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
        Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) :=
    stapledBlockKer_eq_mul_exp_sum_at G hs a U V (fun ℓ ↦ V ℓ * (w ℓ)⁻¹)
  have h1 := abs_le.mp ((abs_sum_stapledLinkAct_rightMove_le R a U V w).trans hK₁)
  have h2 := (sum_stapledLinkAct_pair_rightMove_le R a U V w).trans hK2
  have hlo := Real.exp_le_exp.mpr h1.1
  have hhi := Real.exp_le_exp.mpr h1.2
  refine ⟨?_, ?_, ?_⟩
  · rw [ep, mul_comm (Real.exp (-K₁))]
    exact mul_le_mul_of_nonneg_left hlo hpos.le
  · rw [ep, mul_comm (Real.exp K₁)]
    exact mul_le_mul_of_nonneg_left hhi hpos.le
  · rw [ep, em]
    have e : stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
          Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
          Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ)))) =
        Real.exp ((∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) +
          (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ)))) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ^ 2 := by
      rw [Real.exp_add]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (sq_nonneg _)

/-! ## Section 2. The regional partition integral at three coarse fields -/

/-- A sum of two terms with a bounded product, in the scale of a positive number: for
    `x₀ > 0`, `lam > 0`, `t₁ > 0` with `t₁ x₀ ≤ lam xp ≤ t₂ x₀`, `t₁ t₂ ≤ Q` and
    `xp xm ≤ Q x₀²`: `lam xp + xm / lam ≤ (t₁ + Q / t₁) x₀`. -/
theorem scaled_add_le_of_between {x0 xp xm lam t₁ t₂ Q : ℝ} (hx0 : 0 < x0) (hlam : 0 < lam)
    (ht₁ : 0 < t₁) (h1 : t₁ * x0 ≤ lam * xp) (h2 : lam * xp ≤ t₂ * x0) (hQ : t₁ * t₂ ≤ Q)
    (hprod : xp * xm ≤ Q * x0 ^ 2) : lam * xp + xm / lam ≤ (t₁ + Q / t₁) * x0 := by
  have hu : 0 < lam * xp := lt_of_lt_of_le (mul_pos ht₁ hx0) h1
  have hxp : 0 < xp := (pos_iff_pos_of_mul_pos hu).1 hlam
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Q / t₁ := ⟨_, rfl⟩
  have hqt : q * t₁ = Q := by
    rw [hq]
    exact div_mul_cancel₀ Q ht₁.ne'
  have ht₂q : t₂ ≤ q := by
    rw [hq, le_div_iff₀ ht₁]
    linarith only [hQ]
  have h3 : lam * xp ≤ q * x0 := h2.trans (mul_le_mul_of_nonneg_right ht₂q hx0.le)
  have e : xm / lam = xp * xm / (lam * xp) := by
    rw [div_eq_div_iff hlam.ne' (mul_ne_zero hlam.ne' hxp.ne')]
    ring
  have h4 : xm / lam ≤ Q * x0 ^ 2 / (lam * xp) := by
    rw [e]
    exact div_le_div_of_nonneg_right hprod hu.le
  have h5 : Q * x0 ^ 2 / (lam * xp) ≤ (t₁ + q) * x0 - lam * xp := by
    rw [div_le_iff₀ hu, ← hqt]
    have h6 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)
    nlinarith only [h6]
  rw [← hq]
  linarith only [h4, h5]

set_option maxHeartbeats 800000 in
-- The proof holds eleven integrals over the links of a region and their comparisons.
/-- **THE SECOND DIFFERENCE OF THE REGIONAL FREE ENERGY FROM BELOW, FROM THE BOX LAW.** At one
    exterior `W_out` and three coarse fields `Vp`, `Vm`, `V0`: if at every fine field the
    block kernel at `Vp` lies between `exp (-K₁)` and `exp K₁` times the kernel at `V0` and
    the product of the kernels at `Vp`, `Vm` is at most `exp (2 K)` times the square of the
    kernel at `V0`, and the box integrals of the regional chart density obey the midpoint
    law with a defect `c ≥ -K`, then

        2 c - 2 (off-chart share at V0) (exp (K + c) cosh (K + c + 2 K₁) - 1)
          ≤ regFreeSecondDiff Vm V0 Vp,

    the second difference of minus the logarithm of the partition integral of the region. -/
theorem regFreeSecondDiff_ge_of_box_law_of_kernel_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (Vp Vm V0 : Link4D Nc → G) {c K K₁ : ℝ}
    (hcK : -c ≤ K)
    (hker : ∀ U : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vm ≤
          Real.exp (2 * K) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ^ 2)
    (hbox : -Real.log (boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0 x))) +
        c ≤
      (-Real.log (boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x))) +
        -Real.log (boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm x)))) / 2) :
    2 * c - 2 * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V0 W_out *
        (Real.exp (K + c) * Real.cosh (K + c + 2 * K₁) - 1) ≤
      regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq a β Vm V0 Vp W_out := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D
    infer_instance
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  obtain ⟨hE, -, hZbox, -⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt
  have hfld := continuous_regFineField G hNf Λ W_out
  -- the weight of the region at a coarse field
  obtain ⟨wt, hwt⟩ : ∃ wt : (Link4D Nc → G) → (NonTreeIn4D Nc Nf hNf Λ → G) → ℝ,
      ∀ V W_in, wt V W_in =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    ⟨fun V W_in ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)), fun _ _ ↦ rfl⟩
  have hwt_c : ∀ V, Continuous (wt V) := fun V ↦ by
    have e : wt V = fun W_in ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) := funext (hwt V)
    rw [e]
    exact ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
      (hfld.prodMk continuous_const)).mul ((continuous_wilsonBoltzmann4D G hs β).comp hfld)
  have hwt_pos : ∀ V W_in, 0 < wt V W_in := fun V W_in ↦ by
    rw [hwt]
    exact mul_pos (stapledBlockKer_pos G hs a _ V) (Real.exp_pos _)
  have hwt_int : ∀ V, Integrable (wt V) (nonTreeInHaar4D G Nc Nf hNf Λ) := fun V ↦
    (hwt_c V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the pointwise bounds of the weights
  have hw_lo : ∀ W_in, Real.exp (-K₁) * wt V0 W_in ≤ wt Vp W_in := fun W_in ↦ by
    rw [hwt, hwt, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hker _).1 (Real.exp_pos _).le
  have hw_hi : ∀ W_in, wt Vp W_in ≤ Real.exp K₁ * wt V0 W_in := fun W_in ↦ by
    rw [hwt, hwt, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hker _).2.1 (Real.exp_pos _).le
  have hw_prod : ∀ W_in, wt Vp W_in * wt Vm W_in ≤ Real.exp (2 * K) * wt V0 W_in ^ 2 :=
    fun W_in ↦ by
      rw [hwt, hwt, hwt]
      have h := mul_le_mul_of_nonneg_right
        (hker (extendTreeOne (patchNonTree hNf Λ W_in W_out))).2.2
        (sq_nonneg (wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (extendTreeOne (patchNonTree hNf Λ W_in W_out))))
      nlinarith only [h]
  -- the chart set of the interior values
  obtain ⟨S_in, hS_in⟩ : ∃ S : Set (NonTreeIn4D Nc Nf hNf Λ → G),
      S = (fun W_in ↦ extendTreeOne (patchNonTree hNf Λ W_in W_out)) ⁻¹'
        regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := ⟨_, rfl⟩
  have hSin_m : MeasurableSet S_in := by
    rw [hS_in]
    exact hE.preimage hfld.measurable
  have hmem : ∀ W_in, W_in ∈ S_in ↔ extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
      regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := fun W_in ↦ by
    rw [hS_in]
    rfl
  -- the partition integral and its two parts
  have hZ : ∀ V, regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β V W_out =
      ∫ W_in, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := fun V ↦ by
    unfold regTreeGaugePartition
    refine integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_)
    exact (hwt V W_in).symm
  have hsplit : ∀ V, ∫ W_in, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) =
      (∫ W_in in S_in, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) +
        ∫ W_in in S_inᶜ, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := fun V ↦
    (integral_add_compl hSin_m (hwt_int V)).symm
  have hZc : ∀ V : Link4D Nc → G,
      ∫ W_in in S_in, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
          boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (fun x_Λ ↦
              Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    fun V ↦ by
      have h : (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
              (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
                (extendTreeOne (patchNonTree hNf Λ W_in W_out))
            ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
            boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (fun x_Λ ↦ (1 : ℝ) *
                Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
        regTreeGauge_chartEvent_numerator_eq L hNf Λ a β W_bg_Λ hr_pos hr_lt W_out V
          (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
      have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ (1 : ℝ) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) =
          fun x_Λ ↦
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ) := by
        funext x_Λ
        rw [one_mul]
      rw [hfun] at h
      rw [← h, ← integral_indicator hSin_m]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_)
      by_cases hm : W_in ∈ S_in
      · have hm' := (hmem W_in).1 hm
        change S_in.indicator (wt V) W_in = _
        beta_reduce
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm', mul_one, hwt]
      · have hm' := fun h' ↦ hm ((hmem W_in).2 h')
        change S_in.indicator (wt V) W_in = _
        beta_reduce
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm', mul_zero]
  have hOff : regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V0 W_out =
      (∫ W_in in S_inᶜ, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) /
        ∫ W_in, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold regOffChartRatio regTreeGaugeCondExpect
    rw [hZ V0, ← integral_indicator hSin_m.compl]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_)
    by_cases hm : W_in ∈ S_in
    · have hm' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := fun h' ↦ h' ((hmem W_in).1 hm)
      have hm2 : W_in ∉ S_inᶜ := fun h' ↦ h' hm
      change _ = S_inᶜ.indicator (wt V0) W_in
      beta_reduce
      rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm', mul_zero]
    · have hm' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := fun h' ↦ hm ((hmem W_in).2 h')
      have hm2 : W_in ∈ S_inᶜ := hm
      change _ = S_inᶜ.indicator (wt V0) W_in
      beta_reduce
      rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm', mul_one, hwt]
  -- the numbers
  have hκ : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  have hZcpos : ∀ V, 0 < ∫ W_in in S_in, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) :=
    fun V ↦ by
      rw [hZc V]
      exact (hZbox W_out V).1
  have hbpos : ∀ V, 0 < boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    fun V ↦ (pos_iff_pos_of_mul_pos (hZbox W_out V).1).1 hκ
  have hZpos : ∀ V, 0 < ∫ W_in, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := fun V ↦ by
    rw [← hZ V]
    exact regTreeGaugePartition_pos G hNf Λ hs a β V W_out
  have hZo0 : ∀ V, 0 ≤ ∫ W_in in S_inᶜ, wt V W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) :=
    fun V ↦ setIntegral_nonneg hSin_m.compl fun W_in _ ↦ (hwt_pos V W_in).le
  -- the box law for the chart parts
  have hprodZc : (∫ W_in in S_in, wt Vp W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) *
        (∫ W_in in S_in, wt Vm W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) ≤
      Real.exp (-c) * Real.exp (-c) *
        (∫ W_in in S_in, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) ^ 2 := by
    rw [hZc Vp, hZc Vm, hZc V0]
    obtain ⟨bp, hbp⟩ : ∃ b : ℝ, b = boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ)) := ⟨_, rfl⟩
    obtain ⟨bm, hbm⟩ : ∃ b : ℝ, b = boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm x_Λ)) := ⟨_, rfl⟩
    obtain ⟨b0, hb0⟩ : ∃ b : ℝ, b = boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0 x_Λ)) := ⟨_, rfl⟩
    have hbp0 : 0 < bp := by rw [hbp]; exact hbpos Vp
    have hbm0 : 0 < bm := by rw [hbm]; exact hbpos Vm
    have hb00 : 0 < b0 := by rw [hb0]; exact hbpos V0
    rw [← hbp, ← hbm, ← hb0] at hbox ⊢
    have hbb : bp * bm ≤ Real.exp (-c) * Real.exp (-c) * b0 ^ 2 := by
      have h1 : Real.log (bp * bm) ≤ Real.log (Real.exp (-c) * Real.exp (-c) * b0 ^ 2) := by
        rw [Real.log_mul hbp0.ne' hbm0.ne',
          Real.log_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' (pow_pos hb00 2).ne',
          Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
        push_cast
        linarith only [hbox]
      exact (Real.log_le_log_iff (mul_pos hbp0 hbm0)
        (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (pow_pos hb00 2))).mp h1
    have h2 := mul_le_mul_of_nonneg_left hbb (sq_nonneg
      ((haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
        Fintype.card (NonTreeIn4D Nc Nf hNf Λ)))
    nlinarith only [h2]
  -- the ratio of the chart parts
  have hZc_lo : Real.exp (-K₁) *
        (∫ W_in in S_in, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) ≤
      ∫ W_in in S_in, wt Vp W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hwt_int V0).const_mul _).integrableOn (hwt_int Vp).integrableOn
      hSin_m fun W_in _ ↦ hw_lo W_in
  have hZc_hi : (∫ W_in in S_in, wt Vp W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) ≤
      Real.exp K₁ * ∫ W_in in S_in, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hwt_int Vp).integrableOn ((hwt_int V0).const_mul _).integrableOn
      hSin_m fun W_in _ ↦ hw_hi W_in
  -- names for the eight numbers
  obtain ⟨Zcp, hZcp⟩ : ∃ z : ℝ,
      z = ∫ W_in in S_in, wt Vp W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  obtain ⟨Zcm, hZcm⟩ : ∃ z : ℝ,
      z = ∫ W_in in S_in, wt Vm W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  obtain ⟨Zc0, hZc0⟩ : ∃ z : ℝ,
      z = ∫ W_in in S_in, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  obtain ⟨Zop, hZop⟩ : ∃ z : ℝ,
      z = ∫ W_in in S_inᶜ, wt Vp W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  obtain ⟨Zom, hZom⟩ : ∃ z : ℝ,
      z = ∫ W_in in S_inᶜ, wt Vm W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  obtain ⟨Zo0', hZo0'⟩ : ∃ z : ℝ,
      z = ∫ W_in in S_inᶜ, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := ⟨_, rfl⟩
  have hcp0 : 0 < Zcp := by rw [hZcp]; exact hZcpos Vp
  have hcm0 : 0 < Zcm := by rw [hZcm]; exact hZcpos Vm
  have hc00 : 0 < Zc0 := by rw [hZc0]; exact hZcpos V0
  have hop0 : 0 ≤ Zop := by rw [hZop]; exact hZo0 Vp
  have hom0 : 0 ≤ Zom := by rw [hZom]; exact hZo0 Vm
  have hoo0 : 0 ≤ Zo0' := by rw [hZo0']; exact hZo0 V0
  rw [← hZcp, ← hZcm, ← hZc0] at hprodZc
  rw [← hZcp, ← hZc0] at hZc_lo hZc_hi
  -- the multiplier
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.exp (-c) * Zc0 / Zcp := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos (mul_pos (Real.exp_pos _) hc00) hcp0
  have hlam_lo : Real.exp (-c) * Real.exp (-K₁) ≤ lam := by
    rw [hlam, le_div_iff₀ hcp0]
    have e : Real.exp (-K₁) * Real.exp K₁ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_left hZc_hi
      (mul_pos (Real.exp_pos (-c)) (Real.exp_pos (-K₁))).le
    have h2 : Real.exp (-c) * Real.exp (-K₁) * (Real.exp K₁ * Zc0) = Real.exp (-c) * Zc0 := by
      rw [mul_assoc, ← mul_assoc (Real.exp (-K₁)), e, one_mul]
    linarith only [h1, h2]
  have hlam_hi : lam ≤ Real.exp (-c) * Real.exp K₁ := by
    rw [hlam, div_le_iff₀ hcp0]
    have e : Real.exp K₁ * Real.exp (-K₁) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_left hZc_lo
      (mul_pos (Real.exp_pos (-c)) (Real.exp_pos K₁)).le
    have h2 : Real.exp (-c) * Real.exp K₁ * (Real.exp (-K₁) * Zc0) = Real.exp (-c) * Zc0 := by
      rw [mul_assoc, ← mul_assoc (Real.exp K₁), e, one_mul]
    linarith only [h1, h2]
  -- the chart parts
  have hchart : lam * Zcp + Zcm / lam ≤ 2 * Real.exp (-c) * Zc0 := by
    have e1 : lam * Zcp = Real.exp (-c) * Zc0 := by
      rw [hlam]
      exact div_mul_cancel₀ _ hcp0.ne'
    have e2 : Zcm / lam = Zcp * Zcm / (Real.exp (-c) * Zc0) := by
      rw [hlam, div_div_eq_mul_div, mul_comm Zcm Zcp]
    have h3 : Zcp * Zcm / (Real.exp (-c) * Zc0) ≤ Real.exp (-c) * Zc0 := by
      rw [div_le_iff₀ (mul_pos (Real.exp_pos _) hc00)]
      linarith only [hprodZc]
    linarith only [e1, e2, h3]
  -- the parts off the chart
  have hcB : ∀ W_in, lam * wt Vp W_in + wt Vm W_in / lam ≤
      (Real.exp (-c - 2 * K₁) + Real.exp (2 * K) / Real.exp (-c - 2 * K₁)) * wt V0 W_in :=
    fun W_in ↦ by
      have ea : Real.exp (-c - 2 * K₁) = Real.exp (-c) * Real.exp (-K₁) * Real.exp (-K₁) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      have eb : Real.exp (-c + 2 * K₁) = Real.exp (-c) * Real.exp K₁ * Real.exp K₁ := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      have h1 : Real.exp (-c - 2 * K₁) * wt V0 W_in ≤ lam * wt Vp W_in := by
        rw [ea]
        have h := mul_le_mul hlam_lo (hw_lo W_in)
          (mul_pos (Real.exp_pos _) (hwt_pos V0 W_in)).le hlam0.le
        linarith only [h]
      have h2 : lam * wt Vp W_in ≤ Real.exp (-c + 2 * K₁) * wt V0 W_in := by
        rw [eb]
        have h := mul_le_mul hlam_hi (hw_hi W_in) (hwt_pos Vp W_in).le
          (mul_pos (Real.exp_pos (-c)) (Real.exp_pos K₁)).le
        linarith only [h]
      have h3 : Real.exp (-c - 2 * K₁) * Real.exp (-c + 2 * K₁) ≤ Real.exp (2 * K) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hcK])
      exact scaled_add_le_of_between (hwt_pos V0 W_in) hlam0 (Real.exp_pos _) h1 h2 h3
        (hw_prod W_in)
  have hoff : lam * Zop + Zom / lam ≤
      (Real.exp (-c - 2 * K₁) + Real.exp (2 * K) / Real.exp (-c - 2 * K₁)) * Zo0' := by
    have hint1 : Integrable (fun W_in ↦ lam * wt Vp W_in + wt Vm W_in / lam)
        (nonTreeInHaar4D G Nc Nf hNf Λ) :=
      ((hwt_int Vp).const_mul lam).add ((hwt_int Vm).div_const lam)
    have hint2 : Integrable (fun W_in ↦
        (Real.exp (-c - 2 * K₁) + Real.exp (2 * K) / Real.exp (-c - 2 * K₁)) * wt V0 W_in)
        (nonTreeInHaar4D G Nc Nf hNf Λ) := (hwt_int V0).const_mul _
    have hmono := setIntegral_mono_on hint1.integrableOn hint2.integrableOn
      hSin_m.compl fun W_in _ ↦ hcB W_in
    rw [integral_add ((hwt_int Vp).const_mul lam).integrableOn
      ((hwt_int Vm).div_const lam).integrableOn, integral_const_mul, integral_div,
      integral_const_mul, ← hZop, ← hZom, ← hZo0'] at hmono
    exact hmono
  -- the three partition integrals
  obtain ⟨Zp, hZp⟩ : ∃ z : ℝ, z = Zcp + Zop := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ z : ℝ, z = Zcm + Zom := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ z : ℝ, z = Zc0 + Zo0' := ⟨_, rfl⟩
  have hIp : ∫ W_in, wt Vp W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) = Zp := by
    rw [hsplit Vp, ← hZcp, ← hZop, hZp]
  have hIm : ∫ W_in, wt Vm W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) = Zm := by
    rw [hsplit Vm, ← hZcm, ← hZom, hZm]
  have hI0 : ∫ W_in, wt V0 W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) = Z0 := by
    rw [hsplit V0, ← hZc0, ← hZo0', hZ0]
  have hZp0 : 0 < Zp := by rw [← hIp]; exact hZpos Vp
  have hZm0 : 0 < Zm := by rw [← hIm]; exact hZpos Vm
  have hZ00 : 0 < Z0 := by rw [← hI0]; exact hZpos V0
  rw [← hZo0', hI0] at hOff
  unfold regFreeSecondDiff
  rw [hZ Vp, hZ Vm, hZ V0, hIp, hIm, hI0, hOff]
  -- the linear bound and the product
  obtain ⟨cB, hcBdef⟩ : ∃ x : ℝ,
      x = Real.exp (-c - 2 * K₁) + Real.exp (2 * K) / Real.exp (-c - 2 * K₁) := ⟨_, rfl⟩
  rw [← hcBdef] at hoff
  have hlin : lam * Zp + Zm / lam ≤ 2 * Real.exp (-c) * Zc0 + cB * Zo0' := by
    have e : lam * Zp + Zm / lam = (lam * Zcp + Zcm / lam) + (lam * Zop + Zom / lam) := by
      rw [hZp, hZm, add_div]
      ring
    rw [e]
    linarith only [hchart, hoff]
  have hamgm : Zp * Zm ≤ ((lam * Zp + Zm / lam) / 2) ^ 2 := by
    have e : Zp * Zm = lam * Zp * (Zm / lam) := by
      have e' : lam * Zp * (Zm / lam) = Zp * Zm * (lam / lam) := by ring
      rw [e', div_self hlam0.ne', mul_one]
    rw [e]
    nlinarith only [sq_nonneg (lam * Zp - Zm / lam)]
  have hnn : 0 ≤ (lam * Zp + Zm / lam) / 2 := by
    have h1 := mul_pos hlam0 hZp0
    have h2 := div_pos hZm0 hlam0
    linarith only [h1, h2]
  have hprod : Zp * Zm ≤ ((2 * Real.exp (-c) * Zc0 + cB * Zo0') / 2) ^ 2 :=
    hamgm.trans (pow_le_pow_left₀ hnn (by linarith only [hlin]) 2)
  -- the number E and the logarithms
  obtain ⟨E, hEdef⟩ : ∃ x : ℝ, x = Real.exp (K + c) * Real.cosh (K + c + 2 * K₁) := ⟨_, rfl⟩
  have hKc : 0 ≤ K + c := by linarith only [hcK]
  have hE1 : 1 ≤ E := by
    rw [hEdef]
    have h1 : 1 ≤ Real.exp (K + c) := Real.one_le_exp hKc
    have h2 := Real.one_le_cosh (K + c + 2 * K₁)
    nlinarith only [h1, h2]
  have hcBE : cB = 2 * Real.exp (-c) * E := by
    rw [hcBdef, hEdef, Real.cosh_eq]
    have e1 : Real.exp (-c - 2 * K₁) =
        Real.exp (-c) * (Real.exp (K + c) * Real.exp (-(K + c + 2 * K₁))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have e2 : Real.exp (2 * K) / Real.exp (-c - 2 * K₁) =
        Real.exp (-c) * (Real.exp (K + c) * Real.exp (K + c + 2 * K₁)) := by
      rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [e2, e1]
    ring
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Zo0' / Z0 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact div_nonneg hoo0 hZ00.le
  have hZo : Zo0' = p * Z0 := by
    rw [hp]
    exact (div_mul_cancel₀ Zo0' hZ00.ne').symm
  have hD : (2 * Real.exp (-c) * Zc0 + cB * Zo0') / 2 =
      Real.exp (-c) * (Z0 * (1 + p * (E - 1))) := by
    have hZc0' : Zc0 = Z0 - p * Z0 := by
      rw [← hZo]
      linarith only [hZ0]
    rw [hcBE, hZo, hZc0']
    ring
  rw [hD] at hprod
  have hx0 : 0 ≤ p * (E - 1) := mul_nonneg hp0 (sub_nonneg.mpr hE1)
  have h1p : 0 < 1 + p * (E - 1) := by linarith only [hx0]
  have hlog : Real.log (Zp * Zm) ≤
      Real.log ((Real.exp (-c) * (Z0 * (1 + p * (E - 1)))) ^ 2) :=
    Real.log_le_log (mul_pos hZp0 hZm0) hprod
  rw [Real.log_mul hZp0.ne' hZm0.ne', Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hZ00 h1p).ne', Real.log_exp,
    Real.log_mul hZ00.ne' h1p.ne'] at hlog
  push_cast at hlog
  have hl1 : Real.log (1 + p * (E - 1)) ≤ p * (E - 1) := by
    have h := Real.log_le_sub_one_of_pos h1p
    linarith only [h]
  rw [← hp, ← hEdef]
  linarith only [hlog, hl1]

end

end Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D
